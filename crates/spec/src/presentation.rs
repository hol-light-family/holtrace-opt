//! The text that `holtrace-opt validate` prints for a valid file.
//!
//! A verified checker is only useful if its report shows the theorems that it has
//! checked. These definitions fix the exact report for a replay state, and
//! `crates/verify` proves that the program prints it. No theorem here says that
//! different terms have different texts. The notation avoids the known ways to
//! confuse them: a constant that could be read as a variable is marked with
//! `const`, and names that could be read as other text are in quotes.
//!
//! # Parts
//!
//! - [`text`] prints names and types and sets the length limit.
//! - [`term`] prints terms, with numerals, binders and infix operators.
//! - [`report`] combines axioms, definitions, types and theorems.
//!
//! This file selects the theorems to print, and decides when a term needs brackets
//! or a type.
pub mod text;
pub mod term;
pub mod report;
use crate::hol::Name;
use crate::trace::{state::*,syntax::*};
use vstd::prelude::*;

verus! {

/// Without requested names, every theorem is shown.
pub open spec fn selected(names:Seq<Name>,n:Name)->bool {
    names.len()==0 || names.contains(n)
}

/// The theorems to show, in the order of the file
pub open spec fn named_rows(s:St,names:Seq<Name>)->Seq<(Name,Thm)> {
    s.names.filter(|r:(Name,Thm)|selected(names,r.0))
}

// A same-named inner binder of a different type hides the outer binder.
pub open spec fn bound(binders:Seq<Tm>,t:Tm)->bool
    decreases binders.len()
{
    if binders.len()==0 {false}
    else {match (binders.last(),t) {
        (Tm::Var(m,y),Tm::Var(n,z)) if m==n => y==z,
        _ => bound(binders.drop_last(),t),
    }}
}

/// An enclosing binder has the name n, so a constant n needs a mark.
pub open spec fn shadowed(binders:Seq<Tm>,n:Name)->bool {
    exists|i:int| 0<=i<binders.len() && (#[trigger] binders[i] matches Tm::Var(m,_) && m==n)
}

/// Binding strength of an infix operator, and whether it associates to the right
pub open spec fn infix(n:Seq<u8>)->Option<(u8,bool)> {
    if n==b"==>"@ {Some((4,true))}
    else if n==b"\\/"@ {Some((6,true))}
    else if n==b"/\\"@ {Some((8,true))}
    else if n==b"="@ || n==b"<="@ || n==b"<"@ {Some((12,false))}
    else if n==b","@ {Some((14,true))}
    else if n==b"+"@ {Some((16,false))}
    else if n==b"-"@ {Some((18,false))}
    else if n==b"*"@ {Some((20,false))}
    else if n==b"EXP"@ {Some((24,false))}
    else {None}
}

/// After `args` arguments, every type variable left in `ty` is in `known` or occurs
/// in the type of an argument.
pub open spec fn fixed(ty:Ty, args:nat, known:ISet<Name>)->bool
    decreases args
{
    if args>0 && is_fun(ty) {
        fixed(cod(ty),(args-1) as nat,ISet::new(|n:Name|known.contains(n)||ty_has_var(n,dom(ty))))
    } else {forall|n:Name| #[trigger] ty_has_var(n,ty) ==> known.contains(n)}
}

/// A constant of general type `ty` needs no type annotation if it has `args`
/// arguments: their types determine its type.
pub open spec fn exposed(ty:Ty, args:nat)->bool {fixed(ty,args,ISet::empty())}

}
