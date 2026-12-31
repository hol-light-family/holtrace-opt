pub mod text;
pub mod term;
pub mod report;
use crate::hol::Name;
use crate::trace::{state::*,syntax::*};
use vstd::prelude::*;

verus! {

pub open spec fn selected(names:Seq<Name>,n:Name)->bool {
    names.len()==0 || names.contains(n)
}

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

pub open spec fn fixed(ty:Ty, args:nat, known:ISet<Name>)->bool
    decreases args
{
    if args>0 && is_fun(ty) {
        fixed(cod(ty),(args-1) as nat,ISet::new(|n:Name|known.contains(n)||ty_has_var(n,dom(ty))))
    } else {forall|n:Name| #[trigger] ty_has_var(n,ty) ==> known.contains(n)}
}

pub open spec fn exposed(ty:Ty, args:nat)->bool {fixed(ty,args,ISet::empty())}

}
