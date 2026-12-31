//! HOLTrace 1 record decoding and theorem numbering.
use holtrace_spec::v1::*;
use crate::kernel::replay::*;
use vstd::prelude::*;
use vstd::slice::{slice_subrange, slice_to_vec};

verus! {

fn digit_value(c: u8) -> (d: u8)
    ensures if digit(c) >= 0 { d == digit(c) } else { d == 32 }
{
    if b'0' <= c && c <= b'9' { c - b'0' }
    else if b'A' <= c && c <= b'V' { c - b'A' + 10 }
    else { 32 }
}

struct Cursor<'a> {
    bytes: &'a [u8],
    pos: usize,
}

proof fn digits_at_least(b: Seq<u8>, i: int, n: nat)
    ensures digits(b, i, n).value >= n,
        0 <= i <= b.len() ==> i <= digits(b,i,n).end <= b.len(),
        0 <= i < b.len() && (digit(b[i]) >= 0 || b[i] == b' ') ==> i < digits(b,i,n).end
    decreases b.len() - i
{
    if 0 <= i < b.len() && digit(b[i]) >= 0 {
        digits_at_least(b, i+1, (32*n + digit(b[i])) as nat);
    }
}

proof fn reference_bounds(b: Seq<u8>, i: int, count: nat)
    ensures reference(b,i,count).end >= 0 ==> 0 <= i < reference(b,i,count).end <= b.len()
        && reference(b,i,count).value < count
{
    if 0 <= i < b.len() {
        if b[i] == b'-' { digits_at_least(b,i+1,0); }
        else { digits_at_least(b,i,0); }
    }
}

/// An argument list can succeed only if each of its prefixes consumed a reference per argument.
proof fn argument_prefix(b: Seq<u8>, i: int, n: nat, m: nat, count: nat)
    requires 0 <= i <= b.len(), m <= n, arguments(b,i,n,count).0 >= 0
    ensures i + n <= arguments(b,i,n,count).0 <= b.len(), arguments(b,i,m,count).0 >= 0
    decreases n
{
    if n > 0 {
        let j = arguments(b,i,(n-1) as nat,count).0;
        reference_bounds(b,j,count);
        argument_prefix(b,i,(n-1) as nat,if m < n { m } else { (n-1) as nat },count);
    }
}

impl Cursor<'_> {
    fn number(&mut self) -> (r: Option<usize>)
        ensures
            final(self).bytes == old(self).bytes,
            r is Some <==> number(old(self).bytes@, old(self).pos as int).end >= 0
                && number(old(self).bytes@, old(self).pos as int).value <= usize::MAX,
            r matches Some(n) ==> number(final(self).bytes@, old(self).pos as int)
                == (Field { end: final(self).pos as int, value: n as nat })
                && old(self).pos < final(self).pos <= final(self).bytes.len()
    {
        let start = self.pos;
        let mut n = 0usize;
        while self.pos < self.bytes.len() && digit_value(self.bytes[self.pos]) < 32
            invariant self.bytes == old(self).bytes, start == old(self).pos, start <= self.pos,
                self.pos > start ==> self.pos <= self.bytes.len() && digit(self.bytes@[start as int]) >= 0,
                digits(self.bytes@, start as int, 0) == digits(self.bytes@, self.pos as int, n as nat)
            decreases self.bytes.len() - self.pos
        {
            let d = digit_value(self.bytes[self.pos]);
            if n > (usize::MAX - d as usize) / 32 {
                proof { digits_at_least(self.bytes@, self.pos + 1, (32*n + d) as nat); }
                return None;
            }
            n = n * 32 + d as usize;
            self.pos += 1;
        }
        if self.pos < self.bytes.len() && self.bytes[self.pos] == b' ' { self.pos += 1; }
        if self.pos == start { return None; }
        Some(n)
    }

    fn reference(&mut self, count: usize) -> (r: Option<u32>)
        ensures
            final(self).bytes == old(self).bytes,
            r is Some <==> reference(old(self).bytes@, old(self).pos as int, count as nat).end >= 0
                && reference(old(self).bytes@, old(self).pos as int, count as nat).value <= u32::MAX,
            count <= u32::MAX as nat + 1 ==> (r is Some <==> reference(old(self).bytes@, old(self).pos as int, count as nat).end >= 0),
            r matches Some(n) ==> reference(final(self).bytes@, old(self).pos as int, count as nat)
                == (Field { end: final(self).pos as int, value: n as nat })
                && old(self).pos < final(self).pos <= final(self).bytes.len() && n < count
    {
        proof { reference_bounds(self.bytes@,self.pos as int,count as nat); }
        if self.pos >= self.bytes.len() { return None; }
        let c = self.bytes[self.pos];
        let k: usize = match c {
            b'!' => 1, b'@' => 2, b'#' => 3, b'$' => 4, b'%' => 5,
            b'^' => 6, b'&' => 7, b'*' => 8, b'(' => 9, b')' => 10, _ => 0,
        };
        let n = if k > 0 {
            if k > count { return None; }
            self.pos += 1;
            count - k
        } else if c == b'-' {
            self.pos += 1;
            let k = self.number()?;
            if k == 0 || k > count { return None; }
            count - k
        } else { self.number()? };
        if n >= count || n > u32::MAX as usize { return None; }
        Some(n as u32)
    }

    fn theorem(&mut self, d: &Decoder) -> (r: Option<u32>)
        ensures final(self).bytes == old(self).bytes,
            indexable(d.view()) ==> (r is Some <==> theorem(old(self).bytes@, old(self).pos as int, d.view()).end >= 0),
            r matches Some(n) ==> theorem(final(self).bytes@, old(self).pos as int, d.view())
                == (Field { end: final(self).pos as int, value: n as nat })
                && old(self).pos < final(self).pos <= final(self).bytes.len()
    {
        match &d.claims {
            Some(ids) => { let k = self.reference(ids.len())?; Some(ids[k as usize]) }
            None => self.reference(d.inferences),
        }
    }

    fn finish(&self, line: LineX) -> (r: Option<LineX>)
        ensures r == if self.pos == self.bytes.len() { Some(line) } else { None }
    {
        if self.pos == self.bytes.len() { Some(line) } else { None }
    }

    fn rest(&self) -> (r: Option<Vec<u8>>)
        ensures r is Some <==> self.pos < self.bytes.len(),
            r matches Some(v) ==> v@ == self.bytes@.skip(self.pos as int)
    {
        if self.pos >= self.bytes.len() { return None; }
        Some(slice_to_vec(slice_subrange(self.bytes, self.pos, self.bytes.len())))
    }

    fn arguments(&mut self, n: usize, count: usize) -> (r: Option<Vec<u32>>)
        requires old(self).pos <= old(self).bytes.len()
        ensures final(self).bytes == old(self).bytes,
            count <= u32::MAX as nat + 1 ==> (r is Some <==> arguments(old(self).bytes@, old(self).pos as int,n as nat,count as nat).0 >= 0),
            r matches Some(v) ==>
            arguments(final(self).bytes@, old(self).pos as int, n as nat, count as nat)
                == (final(self).pos as int, nats(v@))
    {
        let ghost b = self.bytes@;
        let ghost start = self.pos as int;
        if n > self.bytes.len() - self.pos {
            proof { if arguments(b,start,n as nat,count as nat).0 >= 0 { argument_prefix(b,start,n as nat,0,count as nat); } }
            return None;
        }
        let mut v = Vec::new();
        while v.len() < n
            invariant v.len() <= n, self.bytes == old(self).bytes, b == self.bytes@, start == old(self).pos as int,
                0 <= start <= b.len(),
                arguments(self.bytes@, old(self).pos as int, v.len() as nat, count as nat)
                    == (self.pos as int, nats(v@))
            decreases n - v.len()
        {
            let id = match self.reference(count) {
                Some(id) => id,
                None => {
                    proof {
                        if arguments(b,start,n as nat,count as nat).0 >= 0 {
                            argument_prefix(b,start,n as nat,(v.len()+1) as nat,count as nat);
                        }
                    }
                    return None;
                },
            };
            let ghost prev = v@;
            v.push(id);
            proof { assert(nats(v@) =~= nats(prev).push(id as nat)); }
        }
        Some(v)
    }

    fn claim(&mut self, count: usize) -> (r: Option<Vec<u32>>)
        requires old(self).pos <= old(self).bytes.len()
        ensures final(self).bytes == old(self).bytes,
            count <= u32::MAX as nat + 1 ==> (r is Some <==> claim_args(old(self).bytes@,old(self).pos as int,count as nat,seq![]) is Some),
            r matches Some(v) ==>
            claim_args(final(self).bytes@, old(self).pos as int, count as nat, seq![]) == Some(nats(v@))
    {
        let mut v = Vec::new();
        proof { assert(nats(v@) =~= seq![]); }
        while self.pos < self.bytes.len()
            invariant self.bytes == old(self).bytes, self.pos <= self.bytes.len(),
                claim_args(self.bytes@, old(self).pos as int, count as nat, seq![])
                    == claim_args(self.bytes@, self.pos as int, count as nat, nats(v@))
            decreases self.bytes.len() - self.pos
        {
            let id = self.reference(count)?;
            let ghost prev = v@;
            v.push(id);
            proof { assert(nats(v@) =~= nats(prev).push(id as nat)); }
        }
        Some(v)
    }

    fn pairs(&mut self, count: usize) -> (r: Option<Vec<(u32, u32)>>)
        requires old(self).pos <= old(self).bytes.len()
        ensures final(self).bytes == old(self).bytes,
            count <= u32::MAX as nat + 1 ==> (r is Some <==> pairs(old(self).bytes@,old(self).pos as int,count as nat,seq![]) is Some),
            r matches Some(v) ==>
            pairs(final(self).bytes@, old(self).pos as int, count as nat, seq![]) == Some(nat2(v@))
    {
        let mut v = Vec::new();
        proof { assert(nat2(v@) =~= seq![]); }
        while self.pos < self.bytes.len()
            invariant self.bytes == old(self).bytes, self.pos <= self.bytes.len(),
                pairs(self.bytes@, old(self).pos as int, count as nat, seq![])
                    == pairs(self.bytes@, self.pos as int, count as nat, nat2(v@))
            decreases self.bytes.len() - self.pos
        {
            let a = self.reference(count)?;
            let b = self.reference(count)?;
            let ghost prev = v@;
            v.push((a, b));
            proof { assert(nat2(v@) =~= nat2(prev).push((a as nat, b as nat))); }
        }
        Some(v)
    }

    fn type_names(&self) -> (r: Option<Vec<Vec<u8>>>)
        ensures r is Some <==> self.pos < self.bytes.len() && self.bytes@[self.pos as int] == 93
            && names(self.bytes@, self.pos + 1, self.pos + 1, seq![]) is Some,
            r matches Some(v) ==> self.pos < self.bytes.len() && self.bytes@[self.pos as int] == 93
            && names(self.bytes@, self.pos + 1, self.pos + 1, seq![]) == Some(names_of(v@))
    {
        if self.pos >= self.bytes.len() || self.bytes[self.pos] != b']' { return None; }
        let mut v = Vec::new();
        proof { assert(names_of(v@) =~= seq![]); }
        let mut i = self.pos + 1;
        let mut start = i;
        while i < self.bytes.len()
            invariant self.pos < start <= i <= self.bytes.len(),
                names(self.bytes@, self.pos + 1, self.pos + 1, seq![])
                    == names(self.bytes@, start as int, i as int, names_of(v@))
            decreases self.bytes.len() - i
        {
            if self.bytes[i] == b']' {
                let part = slice_to_vec(slice_subrange(self.bytes, start, i));
                let ghost prev = v@;
                v.push(part);
                proof { assert(names_of(v@) =~= names_of(prev).push(part@)); }
                start = i + 1;
            }
            i += 1;
        }
        if start == i { Some(v) } else { None }
    }
}

/// Split the bracket-delimited name field shared by both trace formats.
pub(crate) fn type_names_at_start(b:&[u8]) -> (r:Option<Vec<Vec<u8>>>)
    ensures r is Some <==> b.len()>0 && b@[0]==b']' && names(b@,1,1,seq![]) is Some,
        r matches Some(ns) ==> names(b@,1,1,seq![])==Some(names_of(ns@))
{
    (Cursor {bytes:b,pos:0}).type_names()
}

pub struct Decoder {
    types: usize,
    terms: usize,
    inferences: usize,
    definitions: usize,
    claims: Option<Vec<u32>>,
}

/// Every absolute position in the decoder's tables fits a concrete reference.
pub open spec fn indexable(s: State) -> bool {
    let capacity = u32::MAX as nat + 1;
    s.types <= capacity && s.terms <= capacity && s.inferences <= capacity && s.definitions <= capacity
        && (s.claims matches Some(ids) ==> ids.len() <= capacity)
}

impl Decoder {
    pub closed spec fn view(&self) -> State {
        State { types: self.types as nat, terms: self.terms as nat,
                inferences: self.inferences as nat, definitions: self.definitions as nat,
                claims: match self.claims { Some(ids) => Some(nats(ids@)), None => None } }
    }

    pub fn new(claimed: bool) -> (d: Self)
        ensures d.view() == initial(claimed)
    {
        proof { assert(nats(Seq::<u32>::empty()) =~= seq![]); }
        Decoder { types: 0, terms: 0, inferences: 0, definitions: 0,
                  claims: if claimed { Some(Vec::new()) } else { None } }
    }

    fn instruction(&self, b: &[u8]) -> (r: Option<LineX>)
        ensures indexable(self.view()) ==> (r is Some <==> instruction(self.view(), b@) is Some),
            r matches Some(l) ==> instruction(self.view(), b@) == Some(l.v())
    {
        proof { reveal(instruction); }
        if b.len() == 0 { return None; }
        match b[0] {
            b'a' | b'b' | b'c' | b'd' | b'e' | b'f' => self.syntax(b),
            b'R' | b'U' | b'B' | b'E' | b'V' | b'P' | b'Z' | b'F' => self.primitive(b),
            b'S' | b'T' => self.substitution(b),
            b'X' | b'C' | b'A' | b'D' => self.declaration(b),
            b'/' | b't' => self.annotation(b),
            _ => None,
        }
    }

    fn syntax(&self, b: &[u8]) -> (r: Option<LineX>)
        requires b.len() > 0, b[0] == b'a' || b[0] == b'b' || b[0] == b'c' || b[0] == b'd' || b[0] == b'e' || b[0] == b'f'
        ensures indexable(self.view()) ==> (r is Some <==> instruction(self.view(), b@) is Some),
            r matches Some(l) ==> instruction(self.view(), b@) == Some(l.v())
    {
        proof { reveal(instruction); }
        let mut s = Cursor { bytes: b, pos: 1 };
        match b[0] {
            b'a' => Some(LineX::TyVar(s.rest()?)),
            b'b' => {
                let arity = match s.number() {
                    Some(n) => n,
                    None => {
                        proof {
                            let a = number(b@, 1);
                            digits_at_least(b@, 1, 0);
                            if a.end < 0 {
                                assert(a == invalid());
                                assert(arguments(b@, a.end, a.value, self.types as nat).0 == -1);
                            } else {
                                assert(a.value > usize::MAX);
                                assert(0 <= a.end <= b.len());
                                if arguments(b@, a.end, a.value, self.types as nat).0 >= 0 {
                                    argument_prefix(b@, a.end, a.value, 0, self.types as nat);
                                }
                            }
                        }
                        return None;
                    },
                };
                let args = s.arguments(arity, self.types)?;
                Some(LineX::TyApp(s.rest()?, args))
            }
            b'c' => {
                let id = s.reference(self.types)?;
                Some(LineX::Const(s.rest()?, id))
            }
            b'd' => {
                let id = s.reference(self.types)?;
                Some(LineX::Var(s.rest()?, id))
            }
            b'e' => {
                let line = LineX::Comb(s.reference(self.types)?, s.reference(self.terms)?, s.reference(self.terms)?);
                s.finish(line)
            }
            b'f' => {
                let line = LineX::Abs(s.reference(self.types)?, s.reference(self.terms)?, s.reference(self.terms)?);
                s.finish(line)
            }
            _ => None,
        }
    }

    fn primitive(&self, b: &[u8]) -> (r: Option<LineX>)
        requires b.len() > 0, b[0] == b'R' || b[0] == b'U' || b[0] == b'B' || b[0] == b'E' || b[0] == b'V' || b[0] == b'P' || b[0] == b'Z' || b[0] == b'F'
        ensures indexable(self.view()) ==> (r is Some <==> instruction(self.view(), b@) is Some),
            r matches Some(l) ==> instruction(self.view(), b@) == Some(l.v())
    {
        proof { reveal(instruction); }
        let mut s = Cursor { bytes: b, pos: 1 };
        match b[0] {
            b'R' => {
                let line = LineX::Refl(s.reference(self.terms)?);
                s.finish(line)
            }
            b'U' => {
                let line = LineX::Assume(s.reference(self.terms)?);
                s.finish(line)
            }
            b'B' => {
                let line = LineX::Beta(s.reference(self.terms)?);
                s.finish(line)
            }
            b'E' => {
                let line = LineX::MkComb(s.theorem(self)?, s.theorem(self)?);
                s.finish(line)
            }
            b'V' => {
                let line = LineX::Trans(s.theorem(self)?, s.theorem(self)?);
                s.finish(line)
            }
            b'P' => {
                let line = LineX::EqMp(s.theorem(self)?, s.theorem(self)?);
                s.finish(line)
            }
            b'Z' => {
                let line = LineX::Deduct(s.theorem(self)?, s.theorem(self)?);
                s.finish(line)
            }
            b'F' => {
                let line = LineX::AbsR(s.reference(self.terms)?, s.theorem(self)?);
                s.finish(line)
            }
            _ => None,
        }
    }

    fn substitution(&self, b: &[u8]) -> (r: Option<LineX>)
        requires b.len() > 0, b[0] == b'S' || b[0] == b'T'
        ensures indexable(self.view()) ==> (r is Some <==> instruction(self.view(), b@) is Some),
            r matches Some(l) ==> instruction(self.view(), b@) == Some(l.v())
    {
        proof { reveal(instruction); }
        let mut s = Cursor { bytes: b, pos: 1 };
        match b[0] {
            b'S' => Some(LineX::Inst(s.theorem(self)?, s.pairs(self.terms)?)),
            b'T' => Some(LineX::InstType(s.theorem(self)?, s.pairs(self.types)?)),
            _ => None,
        }
    }

    fn declaration(&self, b: &[u8]) -> (r: Option<LineX>)
        requires b.len() > 0, b[0] == b'X' || b[0] == b'C' || b[0] == b'A' || b[0] == b'D'
        ensures indexable(self.view()) ==> (r is Some <==> instruction(self.view(), b@) is Some),
            r matches Some(l) ==> instruction(self.view(), b@) == Some(l.v())
    {
        proof { reveal(instruction); }
        let mut s = Cursor { bytes: b, pos: 1 };
        match b[0] {
            b'X' => {
                let line = LineX::Axiom(s.reference(self.terms)?);
                s.finish(line)
            }
            b'C' => {
                let id = s.reference(self.terms)?;
                Some(LineX::Def(s.rest()?, id))
            }
            b'A' => {
                let ty = s.reference(self.types)?;
                let pred = s.reference(self.terms)?;
                let thm = s.theorem(self)?;
                let mut ns = s.type_names()?;
                if ns.len() < 3 { return None; }
                let ghost orig = ns@;
                let n = ns.remove(0);
                let abs = ns.remove(0);
                let rep = ns.remove(0);
                proof { assert(names_of(ns@) =~= names_of(orig).skip(3)); }
                Some(LineX::TyDef(ty, pred, thm, n, abs, rep, ns))
            },
            b'D' => {
                let line = LineX::TyDef2(s.reference(self.definitions)?);
                s.finish(line)
            }
            _ => None,
        }
    }

    fn annotation(&self, b: &[u8]) -> (r: Option<LineX>)
        requires b.len() > 0, b[0] == b'/' || b[0] == b't'
        ensures indexable(self.view()) ==> (r is Some <==> instruction(self.view(), b@) is Some),
            r matches Some(l) ==> instruction(self.view(), b@) == Some(l.v())
    {
        proof { reveal(instruction); }
        let mut s = Cursor { bytes: b, pos: 1 };
        match b[0] {
            b'/' => {
                let id = s.theorem(self)?;
                Some(LineX::Name(s.rest()?, id))
            }
            b't' => {
                if self.claims.is_none() || self.inferences == 0 || b.len() == 1 { return None; }
                Some(LineX::Claim(s.claim(self.terms)?))
            }
            _ => None,
        }
    }

    fn record(&mut self, l: &LineX) -> (ok: bool)
        ensures !ok ==> final(self).view() == old(self).view(),
            indexable(old(self).view()) && (l.v() is Claim ==> old(self).view().inferences > 0 && old(self).view().claims is Some) ==> ok,
            ok ==> final(self).view() == after(old(self).view(), l.v())
    {
        match l {
            LineX::TyVar(..) | LineX::TyApp(..) => {
                if self.types == usize::MAX { return false; }
                self.types += 1;
            },
            LineX::Const(..) | LineX::Var(..) | LineX::Comb(..) | LineX::Abs(..) => {
                if self.terms == usize::MAX { return false; }
                self.terms += 1;
            },
            LineX::Claim(_) => {
                if self.claims.is_none() || self.inferences == 0 || self.inferences - 1 > u32::MAX as usize { return false; }
                if let Some(ids) = &mut self.claims {
                    let ghost prev = ids@;
                    ids.push((self.inferences - 1) as u32);
                    proof { assert(nats(ids@) =~= nats(prev).push((self.inferences - 1) as nat)); }
                }
            },
            LineX::Name(..) => (),
            _ => {
                if self.inferences == usize::MAX { return false; }
                if let LineX::TyDef(..) = l {
                    if self.definitions == usize::MAX { return false; }
                    self.definitions += 1;
                }
                self.inferences += 1;
            }
        }
        true
    }

    pub fn capacity(&self)->(r:Option<crate::Capacity>)
        ensures r is Some <==> !indexable(self.view()), r matches Some(c) ==> c.reached()
    {
        use crate::{Capacity::OrdinaryReferences, CapacityTable::*};
        let cap=u32::MAX as u64+1;
        if self.types as u64>cap {return Some(OrdinaryReferences(Types,self.types));}
        if self.terms as u64>cap {return Some(OrdinaryReferences(Terms,self.terms));}
        if self.inferences as u64>cap {return Some(OrdinaryReferences(Inferences,self.inferences));}
        if self.definitions as u64>cap {return Some(OrdinaryReferences(Definitions,self.definitions));}
        if let Some(ids)=&self.claims {
            if ids.len() as u64>cap {return Some(OrdinaryReferences(Claims,ids.len()));}
        }
        None
    }

    pub fn read(&mut self, line: &[u8]) -> (r: Result<Option<LineX>, &'static str>)
        ensures
            r is Err ==> final(self).view() == old(self).view(),
            indexable(old(self).view()) ==> (r is Ok <==> decode_line(old(self).view(), line@) is Some),
            r matches Ok(Some(l)) ==> printable_fields(l.v()) && decode_line(old(self).view(), line@) == Some(Some(l.v()))
                && final(self).view() == after(old(self).view(), l.v()),
            r matches Ok(None) ==> decode_line(old(self).view(), line@) == Some(None) && final(self).view() == old(self).view()
    {
        if line.len() == 0 || line[line.len() - 1] != b'\n' {
            return Err("no newline at the end: is the file complete?");
        }
        let b = slice_subrange(line, 0, line.len() - 1);
        proof { assert(b@ =~= line@.drop_last()); }
        if b.len() == 0 { return Err("empty"); }
        let mut i = 0;
        while i < b.len()
            invariant i <= b.len(), line.len() == b.len()+1, b@ == line@.drop_last(),
                forall|j: int| 0 <= j < i ==> 32 <= #[trigger] b@[j] <= 126
            decreases b.len() - i
        {
            if b[i] < 32 || b[i] > 126 {
                proof { assert(line@[i as int] == b@[i as int]); }
                return Err("a character that is not printable ASCII");
            }
            i += 1;
        }
        proof {
            assert(b@ =~= line@.drop_last());
            assert forall|j: int| 0 <= j < line.len() - 1 implies 32 <= #[trigger] line@[j] <= 126 by {
                assert(b@[j] == line@[j]);
            }
            assert(framed(line@));
        }
        if b[0] == b';' || b[0] == b',' { return Ok(None); }
        if b[0] == b't' && self.claims.is_some() && self.inferences == 0 {
            proof { reveal(instruction); }
            return Err("a claim without an inference");
        }
        let l = match self.instruction(b) { Some(l) => l, None => return Err("syntax error") };
        proof { reveal(instruction); }
        if !self.record(&l) { return Err("too many"); }
        proof {crate::proof::spelling::decoder_names(old(self).view(),line@,l);}
        Ok(Some(l))
    }
}

fn equal(a: &[u8], b: &[u8]) -> (r: bool)
    ensures r == (a@ == b@)
{
    if a.len() != b.len() { return false; }
    let mut i = 0;
    while i < a.len()
        invariant i <= a.len(), a.len() == b.len(), forall|j: int| 0 <= j < i ==> #[trigger] a@[j] == b@[j]
        decreases a.len() - i
    {
        if a[i] != b[i] { return false; }
        i += 1;
    }
    proof { assert(a@ =~= b@); }
    true
}

pub fn read_header(b: &[u8]) -> (r: Option<Decoder>)
    ensures r is Some <==> header(b@) is Some,
        r matches Some(d) ==> d.view() == initial(header(b@)->Some_0)
{
    if equal(b, CLAIMED_HEADER.as_bytes()) { Some(Decoder::new(true)) }
    else if equal(b, NOCLAIMS_HEADER.as_bytes()) { Some(Decoder::new(false)) }
    else { None }
}
}
