//! HOLTrace 1 evaluates one operation per record, with explicit operands.

use crate::kernel::{Result, Thm};
use crate::records::{Reader, Tables};

pub struct Replay {
    claims: bool,
    last: Option<Thm>,
}

impl Replay {
    pub fn new(claims: bool) -> Self {
        Self { claims, last: None }
    }

    pub fn line(&mut self, s: &mut Tables, tag: u8, mut r: Reader<'_>) -> Result<()> {
        let t = |r: &mut Reader<'_>| r.reference(&s.terms);
        let y = |r: &mut Reader<'_>| r.reference(&s.types);
        let h = |r: &mut Reader<'_>| r.reference(&s.theorems);
        let p = &mut s.proof;
        let th = match tag {
            b',' | b';' => return Ok(()),
            b'e' | b'f' => {
                let ty = y(&mut r)?;
                let (a, b) = (t(&mut r)?, t(&mut r)?);
                let term = if tag == b'e' {
                    p.apply(a, b)?
                } else {
                    if !p.is_var(a) {
                        return Err("abstraction requires a variable".into());
                    }
                    p.abs(a, b)
                };
                if p.type_of(term) != ty {
                    return Err("incorrect stated type".into());
                }
                s.terms.push(term);
                return r.end();
            }
            b't' if self.claims => {
                let th = self.last.ok_or("claim before an inference")?;
                let mut terms = vec![];
                while !r.is_empty() {
                    terms.push(t(&mut r)?);
                }
                if terms.pop() != Some(p.concl(th)) || terms != p.hyps(th) {
                    return Err("claim differs from inference".into());
                }
                s.theorems.push(th);
                return Ok(());
            }
            b'R' => p.refl(t(&mut r)?)?,
            b'U' => p.assume(t(&mut r)?)?,
            b'B' => p.beta(t(&mut r)?)?,
            b'E' => p.mk_comb(h(&mut r)?, h(&mut r)?)?,
            b'F' => p.mk_abs(t(&mut r)?, h(&mut r)?)?,
            b'V' => p.trans(h(&mut r)?, h(&mut r)?)?,
            b'P' => p.eq_mp(h(&mut r)?, h(&mut r)?)?,
            b'Z' => p.deduct(h(&mut r)?, h(&mut r)?)?,
            b'S' | b'T' => {
                let th = h(&mut r)?;
                let table = if tag == b'S' { &s.terms } else { &s.types };
                let mut pairs = vec![];
                while !r.is_empty() {
                    pairs.push((r.reference(table)?, r.reference(table)?));
                }
                if tag == b'S' {
                    p.instantiate(th, &pairs, true)?
                } else {
                    p.inst_type(th, &pairs)?
                }
            }
            _ => {
                if let Some(th) = s.declaration(tag, r)? {
                    self.number(s, th);
                }
                return Ok(());
            }
        };
        r.end()?;
        self.number(s, th);
        Ok(())
    }

    fn number(&mut self, s: &mut Tables, th: Thm) {
        self.last = Some(th);
        if !self.claims {
            s.theorems.push(th);
        }
    }
}
