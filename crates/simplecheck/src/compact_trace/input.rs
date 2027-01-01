//! A symbol stream with a stack of macro bodies.

use crate::kernel::Result;
use crate::records::Reader;

#[derive(Clone, Copy)]
pub struct Symbol {
    pub tag: u8,
    pub number: u32,
}

pub fn symbols(mut r: Reader<'_>) -> Result<Vec<Symbol>> {
    let mut out = vec![];
    while !r.is_empty() {
        let tag = r.byte()?;
        let number = if b"#-sotaijkl{}[]%~$XY&!".contains(&tag) {
            r.digits()?
        } else if b".*_rubefvwpqzyhgxmn;,@\\?".contains(&tag) {
            0
        } else {
            return Err("unknown expression symbol".into());
        };
        if tag == b'Y' && number >= 1 << 30 {
            return Err("Y takes a 30-bit number".into());
        }
        out.push(Symbol { tag, number });
    }
    Ok(out)
}

#[derive(Clone, Copy)]
pub struct Call {
    body: usize,
    next: usize,
}

#[derive(Default)]
pub struct Input {
    line: Vec<Symbol>,
    at: usize,
    macros: Vec<Vec<Symbol>>,
    checked: bool,
    calls: Vec<Call>,
}

impl Input {
    pub fn start(&mut self, line: Vec<Symbol>) {
        self.line = line;
        self.at = 0;
    }

    pub fn define(&mut self, body: Vec<Symbol>) {
        self.macros.push(body);
        self.checked = false;
    }

    fn check_macros(&mut self) -> Result<()> {
        if self.checked {
            return Ok(());
        }
        #[derive(Clone, Copy, PartialEq)]
        enum State {
            New,
            Open,
            Done,
        }
        let mut state = vec![State::New; self.macros.len()];
        let mut stack = vec![];
        for start in 0..self.macros.len() {
            if state[start] == State::New {
                state[start] = State::Open;
                stack.push(Call { body: start, next: 0 });
            }
            while let Some(frame) = stack.last_mut() {
                let Some(&symbol) = self.macros[frame.body].get(frame.next) else {
                    state[frame.body] = State::Done;
                    stack.pop();
                    continue;
                };
                frame.next += 1;
                if symbol.tag == b'!' {
                    let body = symbol.number as usize;
                    match state.get(body) {
                        Some(State::New) => {
                            state[body] = State::Open;
                            stack.push(Call { body, next: 0 });
                        }
                        Some(State::Open) => return Err("recursive macro".into()),
                        _ => {}
                    }
                }
            }
        }
        self.checked = true;
        Ok(())
    }

    fn resume(&mut self) {
        while self.calls.last().is_some_and(|call| call.next == self.macros[call.body].len()) {
            self.calls.pop();
        }
    }

    pub fn argument(&mut self) -> Result<Call> {
        self.calls.pop().ok_or_else(|| "macro argument outside a macro".into())
    }

    pub fn restore(&mut self, call: Call) {
        self.resume();
        self.calls.push(call);
    }

    pub fn next(&mut self) -> Result<Symbol> {
        loop {
            self.resume();
            let symbol = if let Some(call) = self.calls.last_mut() {
                let symbol = self.macros[call.body][call.next];
                call.next += 1;
                symbol
            } else {
                let symbol = *self.line.get(self.at).ok_or("incomplete expression")?;
                self.at += 1;
                symbol
            };
            if symbol.tag != b'!' {
                return Ok(symbol);
            }
            let body = symbol.number as usize;
            self.check_macros()?;
            if body >= self.macros.len() {
                return Err("undefined macro".into());
            }
            self.calls.push(Call { body, next: 0 });
        }
    }

    pub fn end(&mut self) -> Result<()> {
        self.resume();
        if self.calls.is_empty() && self.at == self.line.len() {
            Ok(())
        } else {
            Err("extra symbols after expression".into())
        }
    }
}
