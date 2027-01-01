//! Numbers, references, and the declarations shared by both formats.

use crate::kernel::{Proof, Result, Thm, Tm, Ty};

#[derive(Clone, Copy)]
pub enum References {
    Absolute,
    Relative,
}

pub struct Reader<'a> {
    rest: &'a [u8],
    references: References,
}

impl<'a> Reader<'a> {
    pub fn new(rest: &'a [u8], references: References) -> Result<Self> {
        if rest.iter().any(|b| !(b' '..=b'~').contains(b)) {
            return Err("expected printable ASCII".into());
        }
        Ok(Self { rest, references })
    }

    pub fn byte(&mut self) -> Result<u8> {
        let (&byte, rest) = self.rest.split_first().ok_or("incomplete record")?;
        self.rest = rest;
        Ok(byte)
    }

    pub fn is_empty(&self) -> bool {
        self.rest.is_empty()
    }

    pub fn end(&self) -> Result<()> {
        if self.is_empty() {
            Ok(())
        } else {
            Err("extra bytes at end of record".into())
        }
    }

    pub fn digits(&mut self) -> Result<u32> {
        let mut value = 0u32;
        let before = self.rest.len();
        while let Some(&byte) = self.rest.first() {
            let digit = match byte {
                b'0'..=b'9' => byte - b'0',
                b'A'..=b'V' => byte - b'A' + 10,
                _ => break,
            };
            value = value.checked_mul(32).and_then(|x| x.checked_add(digit.into())).ok_or("number too large")?;
            self.rest = &self.rest[1..];
        }
        if self.rest.len() == before {
            Err("expected a base-32 number".into())
        } else {
            Ok(value)
        }
    }

    pub fn number(&mut self) -> Result<u32> {
        // An ordinary reader also accepts a blank as the number zero.
        let value = if self.rest.starts_with(b" ") && matches!(self.references, References::Relative) { 0 } else { self.digits()? };
        self.rest = self.rest.strip_prefix(b" ").unwrap_or(self.rest);
        Ok(value)
    }

    pub fn reference<T: Copy>(&mut self, table: &[T]) -> Result<T> {
        if let References::Relative = self.references {
            let byte = *self.rest.first().ok_or("missing reference")?;
            if let Some(distance) = b"!@#$%^&*()".iter().position(|&c| c == byte) {
                self.rest = &self.rest[1..];
                return back(table, distance + 1);
            }
            if byte == b'-' {
                self.rest = &self.rest[1..];
                return back(table, self.number()? as usize);
            }
        }
        entry(table, self.number()? as usize)
    }

    pub fn name(&mut self) -> Result<&'a str> {
        let name = std::str::from_utf8(std::mem::take(&mut self.rest)).map_err(|e| e.to_string())?;
        if name.is_empty() {
            return Err("a name is missing".into());
        }
        Ok(name)
    }
}

pub fn entry<T: Copy>(table: &[T], index: usize) -> Result<T> {
    table.get(index).copied().ok_or_else(|| "reference out of range".into())
}

pub fn back<T: Copy>(table: &[T], distance: usize) -> Result<T> {
    entry(table, table.len().checked_sub(distance).ok_or("reference before start of table")?)
}

pub struct Tables {
    pub proof: Proof,
    pub types: Vec<Ty>,
    pub terms: Vec<Tm>,
    pub theorems: Vec<Thm>,
    pub named: Vec<(Thm, String)>,
    definitions: Vec<Thm>,
}

impl Tables {
    pub fn new() -> Self {
        Self { proof: Proof::new(), types: vec![], terms: vec![], theorems: vec![], named: vec![], definitions: vec![] }
    }

    /// Run one shared declaration. Axioms and definitions return the
    /// theorem that the caller will number according to its format.
    pub fn declaration(&mut self, tag: u8, mut r: Reader<'_>) -> Result<Option<Thm>> {
        let p = &mut self.proof;
        let produced = match tag {
            b'a' => {
                let name = p.name(r.name()?);
                self.types.push(p.type_var(name));
                None
            }
            b'b' => {
                let arity = r.number()?;
                let args = (0..arity).map(|_| r.reference(&self.types)).collect::<Result<Vec<_>>>()?;
                let name = p.name(r.name()?);
                self.types.push(p.type_operator(name, args)?);
                None
            }
            b'c' | b'd' => {
                let ty = r.reference(&self.types)?;
                let name = p.name(r.name()?);
                let t = if tag == b'c' { p.constant(name, ty)? } else { p.var(name, ty) };
                self.terms.push(t);
                None
            }
            b'X' => Some(p.axiom(r.reference(&self.terms)?)?),
            b'C' => {
                let term = r.reference(&self.terms)?;
                let name = r.name()?;
                Some(p.define(term, name)?)
            }
            b'A' => {
                let ty = r.reference(&self.types)?;
                let predicate = r.reference(&self.terms)?;
                let witness = r.reference(&self.theorems)?;
                let (th, representation) = p.type_def(ty, predicate, witness, r.name()?)?;
                self.definitions.push(representation);
                Some(th)
            }
            b'D' => Some(r.reference(&self.definitions)?),
            b'/' => {
                let th = r.reference(&self.theorems)?;
                let name = r.name()?;
                if self.named.iter().any(|(_, n)| n == name) {
                    return Err("duplicate theorem name".into());
                }
                self.named.push((th, name.into()));
                None
            }
            _ => return Err("unknown record".into()),
        };
        r.end()?;
        Ok(produced)
    }
}
