//! The whole report of `validate`: axioms, definitions, types, named theorems and
//! a last line with their numbers.
use crate::presentation::{self,text::NameText,term::*};
use crate::trace::{state::*,syntax::*};
use vstd::prelude::*;
verus! {

/// Hypotheses in kernel order, separated by commas
pub open spec fn hypotheses(s:St,hs:Seq<Tm>,term:NameText,ty:NameText)->Seq<char>
    decreases hs.len()
{
    if hs.len()==0 {seq![]} else {
        hypotheses(s,hs.drop_last(),term,ty)+(if hs.len()==1{seq![]}else{", "@})+statement(s,hs.last(),term,ty)
    }
}
/// Hypotheses, `|-` and the conclusion
pub open spec fn theorem(s:St,h:Thm,term:NameText,ty:NameText)->Seq<char>{
    hypotheses(s,h.hyps,term,ty)+(if h.hyps.len()==0 {"|- "@}else{" |- "@})+statement(s,h.c,term,ty)
}
/// A number and a noun, in the plural unless the number is 1
pub open spec fn count(n:nat,word:Seq<char>)->Seq<char>{
    decimal(n).push(' ')+word+(if n==1 {seq![]}else{seq!['s']})
}
/// One line for an axiom
pub open spec fn axiom_row(s:St,t:Tm,term:NameText,ty:NameText)->Seq<char>{"  |- "@+statement(s,t,term,ty)+seq!['\n']}
/// One line for the definition of a constant
pub open spec fn def_row(s:St,d:(Name,Tm),term:NameText,ty:NameText)->Seq<char>{"  "@+statement(s,d.1,term,ty)+seq!['\n']}
/// One line for the definition of a type, with its second theorem
pub open spec fn type_row(s:St,d:TyDefn,term:NameText,ty:NameText,raw:NameText)->Seq<char>{"  "@+raw(d.ty)+": "@+theorem(s,d.rth,term,ty)+seq!['\n']}
/// One line for a named theorem
pub open spec fn named_row(s:St,d:(Name,Thm),term:NameText,ty:NameText,raw:NameText)->Seq<char>{"  "@+raw(d.0)+": "@+theorem(s,d.1,term,ty)+seq!['\n']}
/// The last line of the report
pub open spec fn summary(shown:nat,ths:nat,axioms:nat,defs:nat,types:nat)->Seq<char>{
    "\nvalid: "@+count(shown,"theorem"@)+", "@+count(ths,"inference"@)+", "@
        +count(axioms,"axiom"@)+", "@+count(defs,"definition"@)+", "@+count(types,"type"@)+seq!['\n']
}
/// The report, for given ways to write names in terms, in types and as labels
pub open spec fn report(s:St,wanted:Seq<Name>,term:NameText,ty:NameText,raw:NameText)->Seq<char>{
    let names=presentation::named_rows(s,wanted);
    let a=s.axioms.map_values(|t:Tm|axiom_row(s,t,term,ty));
    let d=s.defs.map_values(|r:(Name,Tm)|def_row(s,r,term,ty));
    let td=s.tydefs.map_values(|r:TyDefn|type_row(s,r,term,ty,raw));
    let th=names.map_values(|r:(Name,Thm)|named_row(s,r,term,ty,raw));
    "Axioms:\n"@+a.flatten()+"\nDefinitions:\n"@+d.flatten()+"\nTypes:\n"@+td.flatten()+"\nTheorems:\n"@+th.flatten()
        +summary(names.len(),s.ths.len(),s.axioms.len(),s.defs.len(),s.tydefs.len())
}

/// Exact report for either public wire format, whose names are printable bytes.
pub open spec fn wire_report(s:St,wanted:Seq<Name>)->Seq<char> {
    report(s,wanted,|n:Name|ascii_term_name(n),|n:Name|super::text::ascii_type_name(n),
        |n:Name|n.map_values(|b:u8|b as char))
}

}
