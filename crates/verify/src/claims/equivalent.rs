mod facts;
mod import;
mod lookup;
mod rows;

use crate::kernel::arena::*;
use crate::kernel::replay::*;
use holtrace_spec::trace::claims::*;
use holtrace_spec::trace::state::*;
use facts::*;
use rows::*;
use vstd::prelude::*;
verus! {

fn same_rows(k: Kind, left: &Tab, a: &Arena, right: &Tab, b: &Arena, ids: &import::Import) -> (r: bool)
    requires a.wf(), b.wf(), ids.represents(a, b), left.tables(a), right.tables(b)
    ensures r == same_kind(k, left.st@, right.st@)
{
    let x = collect(&Translation { a, b: a, ids: None }, left, k);
    let y = collect(&Translation { a, b, ids: Some(ids) }, right, k);
    match k { Kind::Name => lookup::equal(a, &x, &y), _ => lookup::ordered(a, &x, &y) }
}

/// Compares all HOL declarations and named sequents of two separately replayed traces.
/// Importing the right-hand arena can run out of identifiers.
pub(crate) fn compare(left: &Tab, a: &mut Arena, right: &Tab, b: &Arena) -> (r: Option<bool>)
    requires old(a).wire@ ==> b.wire@, old(a).wf(), b.wf(), left.tables(old(a)), right.tables(b), left.sound(), right.sound()
    ensures final(a).wf(), final(a).ext(old(a)), left.tables(final(a)),
        r is None ==> final(a).full(),
        r matches Some(equal) ==> equal == (holtrace_spec::conversion::lossless::same_exports(left.st@,right.st@) &&
            st_claims(left.st@) == st_claims(right.st@) &&
            left.st@.tycons == right.st@.tycons && left.st@.consts == right.st@.consts &&
            left.decls@.to_set() == right.decls@.to_set())
{
    let m = import::translate(a, b);
    proof { left.tables_ext(a, old(a)); }
    let ids = match m { Some(ids) => ids, None => return None };
    let equal = same_rows(Kind::Axiom, left, a, right, b, &ids) &&
        same_rows(Kind::Definition, left, a, right, b, &ids) &&
        same_rows(Kind::Type, left, a, right, b, &ids) &&
        same_rows(Kind::Name, left, a, right, b, &ids);
    proof {
        let (s, t, d, e) = (left.st@, right.st@, left.decls@, right.decls@);
        rows_agree(s,t);
        if equal {consequences(s,t,d,e);}
    }
    Some(equal)
}
}
