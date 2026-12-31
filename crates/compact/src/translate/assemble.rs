#![allow(unexpected_cfgs)]
use crate::format::Symbol;
#[cfg(feature = "verify")]
use vstd::prelude::*;

#[cfg(all(feature = "verify", verus_keep_ghost_body))]
use holtrace_spec::compact::wire as grammar;

#[cfg(all(feature = "verify", verus_keep_ghost))]
use crate::spec::writer::*;

#[cfg_attr(feature = "verify", verus_spec(ensures
    final(out)@ == old(out)@ + encoded_line(kind,symbols@),
    (forall|i:int| 0<=i<symbols.len() ==> encodable(#[trigger] symbols@[i])) ==>
        grammar::symbols(final(out)@.skip(old(out)@.len() as int).drop_last(),1)
            == Some(symbols@.map_values(|x:Symbol| x.view()))
))]
fn write_line(out: &mut Vec<u8>, kind: u8, symbols: &[Symbol]) {
    out.push(kind);
    let mut i = 0;
    while i < symbols.len() {
        #[cfg(all(feature = "verify", verus_keep_ghost_body))]
        invariant([verus_proof_expr!(i <= symbols.len()
            && out@ == old(out)@ + seq![kind] + encoded_symbols(symbols@.take(i as int)))]);
        #[cfg(all(feature = "verify", verus_keep_ghost_body))]
        decreases((symbols.len() - i,));

        symbols[i].write(out);
        #[cfg(feature = "verify")]
        proof! { assert(symbols@.take(i+1).drop_last() == symbols@.take(i as int)); }
        i += 1;
    }
    #[cfg(feature = "verify")]
    proof! { assert(symbols@.take(i as int) == symbols@); }
    out.push(b'\n');
    #[cfg(feature = "verify")]
    proof! {
        if forall|i:int| 0<=i<symbols.len() ==> encodable(#[trigger] symbols@[i]) {
            crate::proof::writer::expression_round_trip(kind,symbols@);
            assert(out@.skip(old(out)@.len() as int) == encoded_line(kind,symbols@));
        }
    }
}

/// Append the selected macros and interleave the compressed expressions
/// at the recorded byte offsets in the declarations.
#[cfg_attr(feature = "verify", verus_spec(
    requires positions(text@,es@)
    ensures ({
        let n = if es.len() < xs.len() { es.len() } else { xs.len() };
        let from=if n==0 { 0int } else { es@[n-1].0 as int };
        final(out)@ == old(out)@ + macro_bytes(ms@) + inserted(text@,es@,xs@,n as nat) + text@.skip(from)
    })
))]
pub(super) fn write_document(out: &mut Vec<u8>, text: &[u8], es: &[(usize, u8)], ms: &[Vec<Symbol>], xs: &[Vec<Symbol>]) {
    let mut i = 0;
    while i < ms.len() {
        #[cfg(all(feature = "verify", verus_keep_ghost_body))]
        invariant([verus_proof_expr!(i <= ms.len() && out@ == old(out)@ + macro_bytes(ms@.take(i as int)))]);
        #[cfg(all(feature = "verify", verus_keep_ghost_body))]
        decreases((ms.len() - i,));

        write_line(out, b'!', &ms[i]);
        #[cfg(feature = "verify")]
        proof! { assert(ms@.take(i+1).drop_last() == ms@.take(i as int)); }
        i += 1;
    }
    #[cfg(feature = "verify")]
    proof! { assert(ms@.take(i as int) == ms@); }

    let mut from = 0;
    let mut i = 0;
    while i < es.len() && i < xs.len() {
        #[cfg(all(feature = "verify", verus_keep_ghost_body))]
        invariant([verus_proof_expr!(i <= es.len() && i <= xs.len() && from <= text.len()
            && positions(text@,es@)
            && from as int == (if i==0 { 0int } else { es@[i-1].0 as int })
            && out@ == old(out)@ + macro_bytes(ms@) + inserted(text@,es@,xs@,i as nat))]);
        #[cfg(all(feature = "verify", verus_keep_ghost_body))]
        decreases((es.len() - i,));

        let (at, kind) = es[i];
        out.extend_from_slice(&text[from..at]);
        write_line(out, kind, &xs[i]);
        #[cfg(feature = "verify")]
        proof! {
            assert(inserted(text@, es@, xs@, (i + 1) as nat)
                == inserted(text@, es@, xs@, i as nat) + text@.subrange(from as int, at as int)
                   + encoded_line(kind, xs@[i as int]@));
        }
        from = at;
        i += 1;
    }
    out.extend_from_slice(&text[from..]);
}
