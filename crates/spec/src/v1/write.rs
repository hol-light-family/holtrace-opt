//! Writing HOLTrace 1 without claims, and proof that decoding returns the same lines.
//! This writer uses absolute references only. The main result is `ordinary_file`.
use crate::trace::{self, Line, Trace};
use crate::v1::*;
use crate::trace::state::St;
use crate::spelling;
use vstd::prelude::*;

pub mod claimed;

verus! {

/// Expose a stored segment of the file to the parser, one field at a time.
pub proof fn split<A>(b: Seq<A>, i: int, a: Seq<A>, c: Seq<A>)
    requires 0 <= i <= b.len(), b.skip(i) == a + c
    ensures i+a.len() <= b.len(), b.subrange(i,i+a.len()) == a, b.skip(i+a.len()) == c
{
    assert(b.skip(i).len() == b.len()-i);
    assert(b.subrange(i,i+a.len()) =~= a) by {
        assert forall|j:int| 0 <= j < a.len() implies #[trigger] b.subrange(i,i+a.len())[j] == a[j] by {
            assert(b.skip(i)[j] == b[i+j]); assert((a+c)[j] == a[j]);
        }
    }
    assert(b.skip(i+a.len()) =~= c) by {
        assert forall|j:int| 0 <= j < c.len() implies #[trigger] b.skip(i+a.len())[j] == c[j] by {
            assert(b.skip(i)[a.len()+j] == b[i+a.len()+j]); assert((a+c)[a.len()+j] == c[j]);
        }
    }
}

pub proof fn part<A>(b: Seq<A>, i: int, a: Seq<A>, j: int)
    requires 0 <= i, i+a.len() <= b.len(), b.subrange(i,i+a.len()) == a, 0 <= j < a.len()
    ensures b[i+j] == a[j]
{ assert(b.subrange(i,i+a.len())[j] == b[i+j]); }

/// Consume the digits of n in place, leaving the same parser at the suffix.
proof fn scan(b: Seq<u8>, i: int, n: nat)
    requires 0 <= i, i + spelling::base32(n).len() <= b.len(),
        b.subrange(i, i + spelling::base32(n).len()) == spelling::base32(n),
    ensures digits(b, i, 0) == digits(b, i + spelling::base32(n).len(), n), spelling::base32(n).len() > 0,
    decreases n
{
    let d = n % 32;
    let c = if d < 10 { (48 + d) as u8 } else { (55 + d) as u8 };
    if n >= 32 {
        let k = i + spelling::base32(n / 32).len();
        assert(b.subrange(i, k) =~= spelling::base32(n / 32));
        scan(b, i, n / 32);
        part(b,i,spelling::base32(n),spelling::base32(n/32).len() as int);
        assert(b[k] == c);
        assert(digit(c) == d);
        assert(32 * (n / 32) + d == n);
    } else {
        part(b,i,spelling::base32(n),0);
        assert(b[i] == c);
        assert(digit(c) == n);
    }
}

proof fn read_number(b: Seq<u8>, i: int, n: nat)
    requires 0 <= i, i + spelling::field(n).len() <= b.len(),
        b.subrange(i, i + spelling::field(n).len()) == spelling::field(n),
    ensures number(b, i) == (Field { end: i + spelling::field(n).len(), value: n }),
        digit(b[i]) >= 0,
{
    let k = i + spelling::base32(n).len();
    assert(b.subrange(i, k) =~= spelling::base32(n));
    scan(b, i, n);
    part(b,i,spelling::field(n),spelling::base32(n).len() as int);
    assert(b[k] == b' ');
    if digit(b[i]) < 0 {
        assert(digits(b, i, 0).end <= i + 1);
        assert(digits(b, k, n).end == k + 1);
    }
}

proof fn read_ref(b: Seq<u8>, i: int, n: nat, count: nat)
    requires 0 <= i, i + spelling::field(n).len() <= b.len(),
        b.subrange(i, i + spelling::field(n).len()) == spelling::field(n), n < count,
    ensures reference(b, i, count) == (Field { end: i + spelling::field(n).len(), value: n }),
{
    read_number(b, i, n);
    assert(relative(b[i]) == 0);
}

pub proof fn numbers_push(xs: Seq<nat>, x: nat)
    ensures spelling::numbers(xs.push(x)) == spelling::numbers(xs) + spelling::field(x)
    decreases xs.len()
{
    if xs.len() == 0 { reveal_with_fuel(spelling::numbers,2); assert(xs.push(x)[0] == x); assert(xs.push(x).skip(1) =~= Seq::<nat>::empty()); assert(spelling::numbers(xs.push(x)) =~= spelling::numbers(xs)+spelling::field(x)); }
    else {
        assert(xs.push(x).skip(1) =~= xs.skip(1).push(x));
        numbers_push(xs.skip(1), x);
        assert(spelling::numbers(xs.push(x)) =~= spelling::numbers(xs) + spelling::field(x));
    }
}

pub open spec fn bounded(xs: Seq<nat>, count: nat) -> bool {
    forall|j: int| 0 <= j < xs.len() ==> #[trigger] xs[j] < count
}

proof fn read_args(b: Seq<u8>, i: int, xs: Seq<nat>, count: nat)
    requires 0 <= i, i + spelling::numbers(xs).len() <= b.len(),
        b.subrange(i, i + spelling::numbers(xs).len()) == spelling::numbers(xs), bounded(xs, count),
    ensures arguments(b, i, xs.len(), count) == (i + spelling::numbers(xs).len(), xs)
    decreases xs.len()
{
    if xs.len() > 0 {
        let ys = xs.drop_last();
        assert(ys.push(xs.last()) =~= xs);
        numbers_push(ys, xs.last());
        let j = i + spelling::numbers(ys).len();
        assert(b.subrange(i, j) =~= spelling::numbers(ys));
        let n = spelling::field(xs.last());
        assert(b.subrange(j,j+n.len()) =~= n) by {
            assert forall|k:int| 0 <= k < n.len() implies #[trigger] b.subrange(j,j+n.len())[k] == n[k] by {
                part(b,i,spelling::numbers(xs),spelling::numbers(ys).len()+k);
                assert((spelling::numbers(ys)+n)[spelling::numbers(ys).len()+k] == n[k]);
            }
        }
        assert forall|k: int| 0 <= k < ys.len() implies #[trigger] ys[k] < count by { assert(ys[k] == xs[k]); }
        read_args(b, i, ys, count);
        read_ref(b, j, xs.last(), count);
    } else { assert(xs =~= Seq::<nat>::empty()); }
}

pub open spec fn pair_bytes(ps: Seq<(nat, nat)>) -> Seq<u8>
    decreases ps.len()
{
    if ps.len() == 0 { seq![] } else {
        spelling::field(ps[0].0) + spelling::field(ps[0].1) + pair_bytes(ps.skip(1))
    }
}

pub open spec fn bounded_pairs(ps: Seq<(nat, nat)>, count: nat) -> bool {
    forall|j: int| 0 <= j < ps.len() ==> (#[trigger] ps[j]).0 < count && ps[j].1 < count
}

proof fn read_pairs(b: Seq<u8>, i: int, ps: Seq<(nat, nat)>, count: nat, acc: Seq<(nat, nat)>)
    requires 0 <= i <= b.len(), b.skip(i) == pair_bytes(ps), bounded_pairs(ps, count),
    ensures pairs(b, i, count, acc) == Some(acc + ps)
    decreases ps.len()
{
    if ps.len() > 0 {
        let (x, y) = ps[0];
        let rest = pair_bytes(ps.skip(1));
        assert(pair_bytes(ps) =~= spelling::field(x) + (spelling::field(y) + rest));
        split(b,i,spelling::field(x),spelling::field(y)+rest);
        split(b,i+spelling::field(x).len(),spelling::field(y),rest);
        let j = i + spelling::field(x).len();
        let k = j + spelling::field(y).len();
        assert(b.subrange(i, j) =~= spelling::field(x));
        assert(b.subrange(j, k) =~= spelling::field(y));
        read_ref(b, i, x, count); read_ref(b, j, y, count);
        assert(b.skip(k) =~= pair_bytes(ps.skip(1)));
        assert forall|a: int| 0 <= a < ps.skip(1).len() implies
            (#[trigger] ps.skip(1)[a]).0 < count && ps.skip(1)[a].1 < count by { assert(ps.skip(1)[a] == ps[a+1]); }
        read_pairs(b, k, ps.skip(1), count, acc.push((x,y)));
        assert(acc.push((x, y)) + ps.skip(1) =~= acc + ps);
    } else { assert(b.skip(i).len() == b.len()-i); assert(acc + ps =~= acc); }
}

pub open spec fn delimitable(ns: Seq<Seq<u8>>) -> bool {
    forall|j: int| 0 <= j < ns.len() ==> !(#[trigger] ns[j]).contains(b']')
}

proof fn skip_name(b: Seq<u8>, start: int, i: int, end: int, acc: Seq<Seq<u8>>)
    requires 0 <= start <= i <= end < b.len(),
        forall|j: int| start <= j < end ==> #[trigger] b[j] != b']', b[end] == b']',
    ensures names(b, start, i, acc) == names(b, end + 1, end + 1, acc.push(b.subrange(start, end)))
    decreases end - i
{
    if i < end { skip_name(b, start, i + 1, end, acc); }
}

pub proof fn read_names(b: Seq<u8>, i: int, ns: Seq<Seq<u8>>, acc: Seq<Seq<u8>>)
    requires 0 <= i <= b.len(), b.skip(i) == spelling::delimited(ns), delimitable(ns),
    ensures names(b, i, i, acc) == Some(acc + ns)
    decreases ns.len()
{
    if ns.len() > 0 {
        let j = i + ns[0].len();
        let rest = spelling::delimited(ns.skip(1));
        split(b,i,ns[0].push(b']'),rest);
        part(b,i,ns[0].push(b']'),ns[0].len() as int);
        assert(ns[0].push(b']') =~= ns[0] + seq![b']']);
        assert(spelling::delimited(ns) =~= ns[0] + (seq![b']'] + rest));
        split(b,i,ns[0],seq![b']']+rest);
        assert(b.subrange(i, j) =~= ns[0]);
        assert forall|k: int| i <= k < j implies #[trigger] b[k] != b']' by {
            assert(b[k] == ns[0][k-i]); if b[k] == b']' { assert(ns[0].contains(b']')); }
        }
        assert(b[j] == b']');
        skip_name(b, i, i, j, acc);
        assert(b.skip(j+1) =~= spelling::delimited(ns.skip(1)));
        assert forall|k: int| 0 <= k < ns.skip(1).len() implies !(#[trigger] ns.skip(1)[k]).contains(b']') by { assert(ns.skip(1)[k] == ns[k+1]); }
        read_names(b, j+1, ns.skip(1), acc.push(ns[0]));
        assert(acc.push(ns[0]) + ns.skip(1) =~= acc + ns);
    } else { assert(b.skip(i).len() == b.len()-i); assert(acc + ns =~= acc); }
}


/// The fixed operands are followed by a name, a variable-length list or the end of the line.
pub struct Form { pub tag: u8, pub operands: Seq<nat>, pub tail: Seq<u8> }

pub open spec fn form(l: Line) -> Form {
    match l {
        Line::TyVar(n) => Form { tag:b'a', operands:seq![], tail:n },
        Line::TyApp(n,a) => Form { tag:b'b', operands:seq![a.len()], tail:spelling::numbers(a)+n },
        Line::Const(n,y) | Line::Var(n,y) | Line::Def(n,y) | Line::Name(n,y) => {
            let tag = match l { Line::Const(..) => b'c', Line::Var(..) => b'd', Line::Def(..) => b'C', _ => b'/' };
            Form { tag, operands:seq![y], tail:n }
        }
        Line::Comb(y,a,b) | Line::Abs(y,a,b) => {
            Form { tag:if l is Comb { b'e' } else { b'f' }, operands:seq![y,a,b], tail:seq![] }
        }
        Line::Refl(x) | Line::Assume(x) | Line::Beta(x) | Line::Axiom(x) | Line::TyDef2(x) => {
            let tag = match l { Line::Refl(..) => b'R', Line::Assume(..) => b'U', Line::Beta(..) => b'B',
                Line::Axiom(..) => b'X', _ => b'D' };
            Form { tag, operands:seq![x], tail:seq![] }
        }
        Line::MkComb(a,b) | Line::Trans(a,b) | Line::EqMp(a,b) | Line::Deduct(a,b) | Line::AbsR(a,b) => {
            let tag = match l { Line::MkComb(..) => b'E', Line::Trans(..) => b'V', Line::EqMp(..) => b'P',
                Line::Deduct(..) => b'Z', _ => b'F' };
            Form { tag, operands:seq![a,b], tail:seq![] }
        }
        Line::Inst(a,v) | Line::InstType(a,v) =>
            Form { tag:if l is Inst { b'S' } else { b'T' }, operands:seq![a], tail:pair_bytes(v) },
        Line::TyDef(y,t,h,n,a,b,v) =>
            Form { tag:b'A', operands:seq![y,t,h], tail:seq![b']'] + spelling::delimited(seq![n,a,b]+v) },
        Line::Claim(v) => Form { tag:b't', operands:seq![], tail:spelling::numbers(v) },
    }
}

pub open spec fn body(l: Line) -> Seq<u8> {
    let f = form(l);
    seq![f.tag] + spelling::numbers(f.operands) + f.tail
}

/// Conditions imposed by the names and delimiters of a noclaims file.
pub open spec fn writable(l: Line) -> bool {
    match l {
        Line::Claim(_) => false,
        Line::TyVar(n) | Line::TyApp(n,_) | Line::Const(n,_) | Line::Var(n,_) |
        Line::Def(n,_) | Line::Name(n,_) => n.len() > 0 && spelling::printable_name(n),
        Line::TyDef(_,_,_,n,a,b,v) => {
            let ns = seq![n,a,b]+v;
            delimitable(ns) && forall|i:int| 0 <= i < ns.len() ==> spelling::printable_name(#[trigger] ns[i])
        }
        _ => true,
    }
}

/// The byte offset immediately after the first j absolute operands.
spec fn cursor(i:int, xs:Seq<nat>, j:int) -> int { i + spelling::numbers(xs.take(j)).len() }

proof fn suffix_of_numbers(xs:Seq<nat>, j:int)
    requires 0 <= j <= xs.len()
    ensures spelling::numbers(xs) == spelling::numbers(xs.take(j)) + spelling::numbers(xs.skip(j))
    decreases j
{
    if j == 0 { assert(xs.take(0) =~= Seq::<nat>::empty()); assert(xs.skip(0) =~= xs); }
    else {
        let rest=xs.skip(1);
        suffix_of_numbers(rest,j-1);
        assert(xs.take(j)[0] == xs[0]);
        assert(xs.take(j).skip(1) =~= rest.take(j-1));
        assert(xs.skip(j) =~= rest.skip(j-1));
        assert(spelling::numbers(xs) =~= spelling::numbers(xs.take(j)) + spelling::numbers(xs.skip(j)));
    }
}

proof fn slot(b:Seq<u8>, i:int, xs:Seq<nat>, tail:Seq<u8>, j:int)
    requires 0<=i<=b.len(), b.skip(i)==spelling::numbers(xs)+tail, 0<=j<xs.len()
    ensures ({
        let k=cursor(i,xs,j); let e=cursor(i,xs,j+1); let n=xs[j]; let f=Field{end:e,value:n};
        number(b,k)==f && forall|count:nat| n<count ==> #[trigger] reference(b,k,count)==f
    })
{
    let head=spelling::numbers(xs.take(j)); let rest=xs.skip(j);
    suffix_of_numbers(xs,j);
    assert(b.skip(i) =~= head + (spelling::numbers(rest)+tail));
    split(b,i,head,spelling::numbers(rest)+tail);
    let k=cursor(i,xs,j);
    assert(rest[0]==xs[j]);
    assert(b.skip(k) =~= spelling::field(xs[j]) + (spelling::numbers(rest.skip(1))+tail));
    split(b,k,spelling::field(xs[j]),spelling::numbers(rest.skip(1))+tail);
    read_number(b,k,xs[j]);
    assert forall|count:nat| xs[j]<count implies #[trigger] reference(b,k,count) ==
        (Field { end:k+spelling::field(xs[j]).len(), value:xs[j] }) by { read_ref(b,k,xs[j],count); }
    assert(xs.take(j+1) =~= xs.take(j).push(xs[j]));
    numbers_push(xs.take(j),xs[j]);
}

/// The file decoder's four counts are the lengths of the corresponding replay tables.
pub open spec fn counts(s:St) -> State {
    State { types:s.tys.len(), terms:s.tms.len(), inferences:s.ths.len(), definitions:s.tydefs.len(), claims:None }
}


pub open spec fn in_bounds(s:State,l:Line) -> bool {
    match l {
        Line::TyVar(_) => true,
        Line::TyApp(_,a) => bounded(a,s.types),
        Line::Var(_,x) | Line::Const(_,x) => x<s.types,
        Line::Def(_,x) | Line::Refl(x) | Line::Assume(x) | Line::Beta(x) | Line::Axiom(x) => x<s.terms,
        Line::Name(_,x) => x<s.inferences,
        Line::TyDef2(x) => x<s.definitions,
        Line::Comb(y,a,b) | Line::Abs(y,a,b) => y<s.types && a<s.terms && b<s.terms,
        Line::MkComb(a,b) | Line::Trans(a,b) | Line::EqMp(a,b) | Line::Deduct(a,b) => a<s.inferences && b<s.inferences,
        Line::AbsR(a,b) => a<s.terms && b<s.inferences,
        Line::TyDef(y,p,h,..) => y<s.types && p<s.terms && h<s.inferences,
        Line::Inst(i,ps) => i<s.inferences && bounded_pairs(ps,s.terms),
        Line::InstType(i,ps) => i<s.inferences && bounded_pairs(ps,s.types),
        Line::Claim(_) => false,
    }
}

pub proof fn checked_bounds(s:St,l:Line)
    requires trace::step(s,l) is Some, !(l is Claim)
    ensures in_bounds(counts(s),l), after(counts(s),l)==counts(trace::step(s,l)->Some_0)
{
    match l {
        Line::Refl(..) | Line::Assume(..) | Line::Beta(..) | Line::MkComb(..) | Line::Trans(..)
        | Line::EqMp(..) | Line::Deduct(..) | Line::AbsR(..) | Line::Inst(..) | Line::InstType(..) => {
            let r=choose|r| #[trigger] trace::inference_result(s,l,r);
            assert(trace::inference_result(s,l,r));
        }
        _ => {}
    }
}

proof fn fixed_fields(l:Line)
    ensures ({
        let f=form(l); let b=body(l); let xs=f.operands;
        &&& b.len()>0 && b[0]==f.tag && b.skip(1)==spelling::numbers(xs)+f.tail
        &&& cursor(1,xs,0)==1
        &&& 1<=cursor(1,xs,xs.len() as int)<=b.len()
        &&& b.skip(cursor(1,xs,xs.len() as int))==f.tail
        &&& forall|i:int| 0<=i<xs.len() ==>
            #[trigger] number(b,cursor(1,xs,i))==(Field{end:cursor(1,xs,i+1),value:xs[i]})
        &&& forall|i:int,n:nat| 0<=i<xs.len() && xs[i]<n ==>
            #[trigger] reference(b,cursor(1,xs,i),n)==(Field{end:cursor(1,xs,i+1),value:xs[i]})
    })
{
    let f=form(l); let b=body(l); let xs=f.operands;
    assert(b.skip(1) =~= spelling::numbers(xs)+f.tail);
    split(b,1,spelling::numbers(xs),f.tail);
    assert(xs.take(0) =~= Seq::<nat>::empty());
    assert(xs.take(xs.len() as int) =~= xs);
    assert forall|i:int| 0<=i<xs.len() implies #[trigger] number(b,cursor(1,xs,i))==(Field{end:cursor(1,xs,i+1),value:xs[i]})
        by { slot(b,1,xs,f.tail,i); }
    assert forall|i:int,n:nat| 0<=i<xs.len() && xs[i]<n implies #[trigger] reference(b,cursor(1,xs,i),n)==(Field{end:cursor(1,xs,i+1),value:xs[i]})
        by { slot(b,1,xs,f.tail,i); }
}

proof fn decode_instruction(s:St, l:Line)
    requires writable(l), trace::step(s,l) is Some
    ensures instruction(counts(s),body(l)) == Some(l), after(counts(s),l) == counts(trace::step(s,l)->Some_0)
{
    checked_bounds(s,l);
    read_instruction(counts(s),l);
}

pub open spec fn syntax(l:Line) -> bool {
    l is TyVar || l is TyApp || l is Const || l is Var || l is Comb || l is Abs
}

pub open spec fn aligned_claims(cs:State) -> bool {
    cs.claims is None || (cs.claims->Some_0.len()==cs.inferences &&
        forall|i:int| 0<=i<cs.inferences ==> #[trigger] cs.claims->Some_0[i]==i)
}

proof fn numbered_theorem(cs:State,b:Seq<u8>,i:int)
    requires aligned_claims(cs), reference(b,i,cs.inferences).end >= 0,
        reference(b,i,cs.inferences).value < cs.inferences
    ensures theorem(b,i,cs)==reference(b,i,cs.inferences)
{
    if let Some(ids)=cs.claims { assert(ids[reference(b,i,cs.inferences).value as int]==reference(b,i,cs.inferences).value); }
}

proof fn theorem_fields(cs:State,l:Line)
    requires aligned_claims(cs) || syntax(l)
    ensures ({
        let b=body(l); let xs=form(l).operands;
        aligned_claims(cs) ==> forall|j:int| 0<=j<xs.len() && xs[j]<cs.inferences ==>
            #[trigger] theorem(b,cursor(1,xs,j),cs)==(Field{end:cursor(1,xs,j+1),value:xs[j]})
    })
{
    let b=body(l); let xs=form(l).operands;
    fixed_fields(l);
    if aligned_claims(cs) {
        assert forall|j:int| 0<=j<xs.len() && xs[j]<cs.inferences implies
            #[trigger] theorem(b,cursor(1,xs,j),cs)==(Field{end:cursor(1,xs,j+1),value:xs[j]})
            by { numbered_theorem(cs,b,cursor(1,xs,j)); }
    }
}

proof fn read_syntax(cs:State,l:Line)
    requires writable(l), in_bounds(cs,l), aligned_claims(cs) || syntax(l), matches!(l,Line::TyVar(..) | Line::TyApp(..) | Line::Const(..) | Line::Var(..) | Line::Comb(..) | Line::Abs(..))
    ensures instruction(cs,body(l)) == Some(l)
{
    let xs=form(l).operands; let b=body(l);
    let end=cursor(1,xs,xs.len() as int);
    fixed_fields(l); theorem_fields(cs,l); reveal(instruction);
    match l {
        Line::TyVar(..) => {}
        Line::TyApp(n,a) => {
            split(b,end,spelling::numbers(a),n);
            read_args(b,end,a,cs.types);
        }
        Line::Const(..) => {}
        Line::Var(..) => {}
        Line::Comb(..) => {}
        Line::Abs(..) => {}
        _ => {},
    }
}

#[verifier::rlimit(20)]
proof fn read_inference(cs:State,l:Line)
    requires writable(l), in_bounds(cs,l), aligned_claims(cs) || syntax(l), matches!(l,Line::Refl(..) | Line::Assume(..) | Line::Beta(..) | Line::MkComb(..) | Line::Trans(..) | Line::EqMp(..) | Line::Deduct(..) | Line::AbsR(..) | Line::Inst(..) | Line::InstType(..))
    ensures instruction(cs,body(l)) == Some(l)
{
    let xs=form(l).operands; let b=body(l);
    let end=cursor(1,xs,xs.len() as int);
    fixed_fields(l); theorem_fields(cs,l); reveal(instruction);
    match l {
        Line::Refl(..) => {}
        Line::Assume(..) => {}
        Line::Beta(..) => {}
        Line::MkComb(..) => {}
        Line::Trans(..) => {}
        Line::EqMp(..) => {}
        Line::Deduct(..) => {}
        Line::AbsR(..) => {}
        Line::Inst(_,ps) => {
            read_pairs(b,end,ps,cs.terms,seq![]);
            assert(seq![]+ps =~= ps);
        }
        Line::InstType(_,ps) => {
            read_pairs(b,end,ps,cs.types,seq![]);
            assert(seq![]+ps =~= ps);
        }
        _ => {},
    }
}

proof fn read_declaration(cs:State,l:Line)
    requires writable(l), in_bounds(cs,l), aligned_claims(cs) || syntax(l), matches!(l,Line::Axiom(..) | Line::Def(..) | Line::TyDef(..) | Line::TyDef2(..) | Line::Name(..))
    ensures instruction(cs,body(l)) == Some(l)
{
    let xs=form(l).operands; let b=body(l);
    let end=cursor(1,xs,xs.len() as int);
    fixed_fields(l); theorem_fields(cs,l); reveal(instruction);
    match l {
        Line::Axiom(..) => {}
        Line::Def(..) => {}
        Line::TyDef(_,_,_,n,a,z,v) => {
            let ns=seq![n,a,z]+v;
            split(b,end,seq![b']'],spelling::delimited(ns));
            part(b,end,seq![b']'],0);
            read_names(b,end+1,ns,seq![]);
            assert(seq![]+ns =~= ns);
            assert(ns[0]==n && ns[1]==a && ns[2]==z);
            assert(ns.skip(3) =~= v);
        }
        Line::TyDef2(..) => {}
        Line::Name(..) => {}
        _ => {},
    }
}

proof fn read_instruction(cs:State,l:Line)
    requires writable(l), in_bounds(cs,l), aligned_claims(cs) || syntax(l)
    ensures instruction(cs,body(l)) == Some(l)
{
    match l {
        Line::TyVar(..) | Line::TyApp(..) | Line::Const(..) | Line::Var(..) | Line::Comb(..) | Line::Abs(..) => read_syntax(cs,l),
        Line::Refl(..) | Line::Assume(..) | Line::Beta(..) | Line::MkComb(..) | Line::Trans(..) | Line::EqMp(..) | Line::Deduct(..) | Line::AbsR(..) | Line::Inst(..) | Line::InstType(..) => read_inference(cs,l),
        Line::Axiom(..) | Line::Def(..) | Line::TyDef(..) | Line::TyDef2(..) | Line::Name(..) => read_declaration(cs,l),
        Line::Claim(_) => {},
    }
}

pub proof fn printable_join(a:Seq<u8>,b:Seq<u8>)
    requires spelling::printable_name(a), spelling::printable_name(b)
    ensures spelling::printable_name(a+b)
{
    assert forall|i:int| 0 <= i < (a+b).len() implies 32 <= #[trigger] (a+b)[i] <= 126 by {
        if i < a.len() { assert(32<=a[i]<=126); } else { assert(32<=b[i-a.len()]<=126); }
    }
}

proof fn printable_push(a:Seq<u8>,b:u8)
    requires spelling::printable_name(a), 32<=b<=126
    ensures spelling::printable_name(a.push(b))
{
    assert forall|i:int| 0 <= i < a.push(b).len() implies 32 <= #[trigger] a.push(b)[i] <= 126 by {
        if i < a.len() { assert(32<=a[i]<=126); }
    }
}

pub proof fn printable_number(n:nat)
    ensures spelling::printable_name(spelling::base32(n)), spelling::printable_name(spelling::field(n))
    decreases n
{
    let d = n%32;
    let c = if d<10 { (48+d) as u8 } else { (55+d) as u8 };
    if n>=32 {
        printable_number(n/32);
        printable_push(spelling::base32(n/32),c);
    } else { assert(spelling::base32(n)[0]==c); }
    printable_push(spelling::base32(n),b' ');
}

proof fn printable_numbers(xs:Seq<nat>)
    ensures spelling::printable_name(spelling::numbers(xs))
    decreases xs.len()
{
    if xs.len()>0 {
        printable_number(xs[0]);
        printable_numbers(xs.skip(1));
        printable_join(spelling::field(xs[0]),spelling::numbers(xs.skip(1)));
    }
}

proof fn printable_pairs(xs:Seq<(nat,nat)>)
    ensures spelling::printable_name(pair_bytes(xs))
    decreases xs.len()
{
    if xs.len()>0 {
        printable_number(xs[0].0); printable_number(xs[0].1);
        printable_pairs(xs.skip(1));
        printable_join(spelling::field(xs[0].0),spelling::field(xs[0].1));
        printable_join(spelling::field(xs[0].0)+spelling::field(xs[0].1),pair_bytes(xs.skip(1)));
    }
}

proof fn printable_names(xs:Seq<Seq<u8>>)
    requires forall|i:int| 0<=i<xs.len() ==> spelling::printable_name(#[trigger] xs[i])
    ensures spelling::printable_name(spelling::delimited(xs))
    decreases xs.len()
{
    if xs.len()>0 {
        assert forall|i:int| 0<=i<xs.skip(1).len() implies spelling::printable_name(#[trigger] xs.skip(1)[i]) by {
            assert(xs.skip(1)[i]==xs[i+1]);
        }
        printable_names(xs.skip(1));
        printable_push(xs[0],b']');
        printable_join(xs[0].push(b']'),spelling::delimited(xs.skip(1)));
    }
}

proof fn frame(l:Line)
    requires writable(l) || l is Claim
    ensures framed(body(l).push(10)), body(l).len()>0, body(l)[0]!=b';', body(l)[0]!=b','
{
    let f=form(l);
    match l {
        Line::TyApp(n,a) => { printable_numbers(a); printable_join(spelling::numbers(a),n); }
        Line::TyDef(_,_,_,n,a,b,v) => {
            let ns=seq![n,a,b]+v;
            printable_names(ns);
            assert(seq![b']'][0]==b']');
            printable_join(seq![b']'],spelling::delimited(ns));
        }
        Line::Inst(_,pairs) | Line::InstType(_,pairs) => { printable_pairs(pairs); }
        Line::Claim(xs) => printable_numbers(xs),
        Line::TyVar(..) | Line::Const(..) | Line::Var(..) | Line::Def(..) | Line::Name(..) |
        Line::Comb(..) | Line::Abs(..) | Line::Refl(..) | Line::Assume(..) | Line::Beta(..) |
        Line::Axiom(..) | Line::TyDef2(..) | Line::MkComb(..) | Line::Trans(..) |
        Line::EqMp(..) | Line::Deduct(..) | Line::AbsR(..) => {}
    }
    assert(seq![f.tag][0]==f.tag);
    printable_numbers(f.operands);
    printable_join(seq![f.tag],spelling::numbers(f.operands));
    printable_join(seq![f.tag]+spelling::numbers(f.operands),f.tail);
    let b=body(l);
    assert forall|i:int| 0<=i<b.len() implies 32<=#[trigger] b.push(10u8)[i]<=126 by { assert(32<=b[i]<=126); }
}

/// A decoded proof with ordinary file names and no claim instructions can be
/// written as an unbounded, LF-terminated HOLTrace 1 noclaims file.
pub proof fn ordinary_file(t:Trace, requested:Seq<Seq<u8>>) -> (records:Seq<Seq<u8>>)
    requires trace::replay(t) is Some, forall|i:int| 0<=i<t.len() ==> writable(#[trigger] t[i])
    ensures records.len()>0, records[0]==header_bytes(false),
        decode(records) == Some((counts(trace::replay(t)->Some_0),t)),
        validate(records) == trace::replay(t), ({
            let s=trace::replay(t)->Some_0;
            s.names.len()>0 && (forall|i:int| 0<=i<requested.len() ==> crate::trace::state::has_name(s,#[trigger] requested[i]))
                ==> accepts_bytes(records.flatten(),requested,s)
        })
    decreases t.len()
{
    let s=trace::replay(t)->Some_0;
    let records = if t.len()==0 {
        headers_differ();
        let rs=seq![header_bytes(false)];
        assert(rs[0]==header_bytes(false));
        assert(t =~= Seq::<Line>::empty());
        rs
    } else {
        let p=t.drop_last(); let l=t.last();
        assert forall|i:int| 0<=i<p.len() implies writable(#[trigger] p[i]) by { assert(p[i]==t[i]); }
        let old=ordinary_file(p,requested);
        let b=body(l);
        let line=b.push(10);
        frame(l);
        decode_instruction(trace::replay(p)->Some_0,l);
        assert(line.drop_last() =~= b);
        assert(decode_line(counts(trace::replay(p)->Some_0),line)==Some(Some(l)));
        let rs=old.push(line);
        assert(old.len()>0);
        assert(rs.drop_last() =~= old);
        assert(p.push(l) =~= t);
        rs
    };
    assert(decode(records)==Some((counts(s),t)));
    if s.names.len()>0 && (forall|i:int| 0<=i<requested.len() ==> crate::trace::state::has_name(s,#[trigger] requested[i])) {
        assert(accepts(records,requested,s));
    }
    records
}

/// The LF-terminated spelling of a successful step for an ordinary file.
pub proof fn encoded_step(s:St,l:Line,cs:State)
    requires writable(l),trace::step(s,l) is Some,
        cs == (State {claims:cs.claims,..counts(s)}),aligned_claims(cs) || syntax(l)
    ensures decode_line(cs,body(l).push(10)) == Some(Some(l)),
        after(cs,l) == (State {claims:cs.claims,..counts(trace::step(s,l)->Some_0)})
{
    checked_bounds(s,l);
    assert(in_bounds(cs,l)) by { match l {_=>{}} }
    read_instruction(cs,l); frame(l);
    assert(body(l).push(10).drop_last() =~= body(l));
    match l {_=>{}}
}
}
