//! The line and macro frames consumed by compact expressions.
#![allow(unexpected_cfgs)]
use holtrace_spec::compact::{cursor,wire};
use super::macros::Macros;
pub use crate::compact_wire::{format::Symbol as WireSymbol,reader::Token};
#[cfg(verus_keep_ghost)]
pub use crate::compact_wire::reader::symbols;
use vstd::prelude::*;

verus! {

#[derive(Clone,Copy)]
pub struct Symbol { pub op:u8, pub number:u32 }

impl Symbol {
    pub open spec fn value(self)->wire::Symbol { wire::Symbol { op:self.op, number:self.number as nat } }

    #[inline]
    fn from_wire(s:WireSymbol)->(r:Self)
        ensures r.value()==s.view()
    { Self { op:s.op.letter(), number:s.number } }
}

pub open spec fn macro_symbols(xs:Seq<WireSymbol>)->wire::Symbols {
    xs.map_values(|s:WireSymbol| s.view())
}
pub open spec fn bodies(ms:&Vec<Vec<WireSymbol>>)->cursor::Macros {
    ms@.map_values(|xs:Vec<WireSymbol>| macro_symbols(xs@))
}

proof fn rest_resume(ms:cursor::Macros,k:cursor::Cursor)
    ensures cursor::resume(ms,k).rest==k.rest
    decreases k.stack.len()
{
    if k.stack.len()>0 {
        let f=k.stack.last();
        if f.body<ms.len() && f.offset>=ms[f.body as int].len() {
            rest_resume(ms,cursor::Cursor{stack:k.stack.drop_last(),..k});
        }
    }
}

#[derive(Clone,Copy)]
pub struct Frame { pub body:usize, pub offset:usize }

impl Frame {
    pub open spec fn remaining(self,ms:&Vec<Vec<WireSymbol>>)->nat {cursor::work::frame(bodies(ms),self.value())}
    pub open spec fn value(self)->cursor::Frame { cursor::Frame {body:self.body as nat,offset:self.offset as nat} }
}

pub struct Input<'a> { line:&'a [Token], offset:usize, frames:Vec<Frame> }

impl<'a> Input<'a> {
    pub open spec fn remaining(&self,ms:&Vec<Vec<WireSymbol>>)->nat {cursor::work::remaining(bodies(ms),self.value())}
    pub closed spec fn value(&self)->cursor::Cursor {
        cursor::Cursor {
            rest:symbols(self.line@).skip(self.offset as int),
            stack:self.frames@.map_values(|f:Frame| f.value()),
        }
    }
    pub closed spec fn valid(&self,ms:&Vec<Vec<WireSymbol>>)->bool {
        self.offset<=self.line.len() && forall|i:int| 0<=i<self.frames.len() ==> (#[trigger] self.frames@[i]).body<ms.len()
    }
    pub fn new(line:&'a [Token])->(r:Self)
        ensures r.value()==cursor::start(symbols(line@)), forall|ms:&Vec<Vec<WireSymbol>>| #[trigger] r.valid(ms)
    {
        let r=Input { line, offset:0, frames:Vec::new() };
        assert(r.value().rest =~= symbols(line@));
        assert(r.value().stack =~= seq![]);
        r
    }
    fn resume(&mut self,ms:&Vec<Vec<WireSymbol>>)
        requires old(self).valid(ms)
        ensures final(self).valid(ms), final(self).value()==cursor::resume(bodies(ms),old(self).value()),
            final(self).frames@.len()>0 ==> final(self).frames@.last().offset<ms@[final(self).frames@.last().body as int].len()
    {
        while self.frames.len()>0
            invariant self.valid(ms), cursor::resume(bodies(ms),self.value())==cursor::resume(bodies(ms),old(self).value())
            decreases self.frames.len()
        {
            let f=self.frames[self.frames.len()-1];
            if f.offset<ms[f.body].len() {return;}
            let ghost k=self.value();
            self.frames.pop();
            assert(self.value().stack =~= k.stack.drop_last());
        }
    }
    fn get(&mut self,ms:&Vec<Vec<WireSymbol>>)->(out:Option<Symbol>)
        requires old(self).valid(ms)
        ensures final(self).valid(ms),
            match out {
                Some(x)=>cursor::get(bodies(ms),old(self).value())==Some((x.value(),final(self).value())),
                None=>cursor::get(bodies(ms),old(self).value()) is None,
            }
    {
        self.resume(ms);
        let ghost k=self.value();
        if self.frames.len()>0 {
            let last=self.frames.len()-1;
            let f=self.frames[last];
            let x=Symbol::from_wire(ms[f.body][f.offset]);
            self.frames[last].offset+=1;
            assert(self.value().stack =~= k.stack.drop_last().push(cursor::Frame{offset:f.offset as nat+1,..f.value()}));
            Some(x)
        } else if self.offset<self.line.len(){
            let x=Symbol::from_wire(self.line[self.offset].symbol);
            self.offset+=1;
            assert(self.value().rest =~= k.rest.skip(1));
            Some(x)
        } else {None}
    }
    /// Fuel witnesses the finite number of macro calls consumed by this
    /// read. The witness is erased from the executable.
    pub fn next(&mut self,ms:&mut Macros)->(result:(Option<Symbol>,Ghost<nat>))
        requires old(ms).valid(),old(self).valid(&old(ms).rows)
        ensures final(ms).valid(),final(ms).rows==old(ms).rows,final(self).valid(&final(ms).rows),
            result.0 is Some ==> final(self).remaining(&final(ms).rows)<old(self).remaining(&old(ms).rows),
            result.0 is None ==> forall|f:nat| #[trigger] cursor::next(bodies(&old(ms).rows),old(self).value(),f) is None,
            result.0 matches Some(x) ==> cursor::next(bodies(&old(ms).rows),old(self).value(),result.1@)
                ==Some((x.value(),final(self).value()))
    {
        let ghost mut calls=0nat;
        loop
            invariant ms.valid(), ms.rows==old(ms).rows,self.valid(&ms.rows),
                forall|f:nat| #[trigger] cursor::next(bodies(&ms.rows),old(self).value(),f) is Some ==>
                    f>=calls && cursor::next(bodies(&ms.rows),self.value(),(f-calls) as nat)==cursor::next(bodies(&ms.rows),old(self).value(),f),
                forall|f:nat| (#[trigger] cursor::next(bodies(&ms.rows),self.value(),f)) is Some ==>
                    cursor::next(bodies(&ms.rows),old(self).value(),f+calls) ==
                        cursor::next(bodies(&ms.rows),self.value(),f)
            decreases cursor::work::remaining(bodies(&ms.rows),self.value())
        {
            let ghost before=self.value();
            let x=match self.get(&ms.rows){Some(x)=>x,None=>return(None,Ghost(0nat))};
            proof {cursor::work::got(bodies(&ms.rows),before,x.value(),self.value());}
            if x.op!=b'!' {
                assert(cursor::next(bodies(&ms.rows),before,1)==Some((x.value(),self.value())));
                assert(cursor::next(bodies(&ms.rows),old(self).value(),1+calls)==cursor::next(bodies(&ms.rows),before,1));
                proof {cursor::work::next_spends(bodies(&ms.rows),old(self).value(),x.value(),self.value(),calls+1);}
                return (Some(x),Ghost(calls+1));
            }
            if x.number as usize>=ms.rows.len() || !ms.check() {return(None,Ghost(0nat));}
            let ghost caller=self.value();
            let ghost prev=self.value().stack;
            self.frames.push(Frame{body:x.number as usize,offset:0});
            assert(self.value().stack =~= prev.push(cursor::Frame{body:x.number as nat,offset:0}));
            proof {cursor::work::pushed(bodies(&ms.rows),caller,cursor::Frame{body:x.number as nat,offset:0});}
            assert forall|f:nat| (#[trigger] cursor::next(bodies(&ms.rows),self.value(),f)) is Some implies
                cursor::next(bodies(&ms.rows),old(self).value(),f+(calls+1)) ==
                    cursor::next(bodies(&ms.rows),self.value(),f) by {
                 assert(cursor::next(bodies(&ms.rows),before,f+1)==cursor::next(bodies(&ms.rows),self.value(),f));
                 assert(cursor::next(bodies(&ms.rows),old(self).value(),(f+1)+calls)==cursor::next(bodies(&ms.rows),before,f+1));
            }
            assert forall|f:nat| #[trigger] cursor::next(bodies(&ms.rows),old(self).value(),f) is Some implies
                f>=calls+1 && cursor::next(bodies(&ms.rows),self.value(),(f-calls-1) as nat)==cursor::next(bodies(&ms.rows),old(self).value(),f) by {
                assert(cursor::next(bodies(&ms.rows),before,(f-calls) as nat) is Some);
                reveal(cursor::next);
            }
            proof { calls=calls+1; }
        }
    }
    pub fn leave(&mut self,ms:&Vec<Vec<WireSymbol>>)->(out:Option<Frame>)
        requires old(self).valid(ms)
        ensures final(self).valid(ms), match out {
            Some(f)=>f.body<ms.len() && old(self).remaining(ms)==final(self).remaining(ms)+f.remaining(ms) && cursor::leave(old(self).value())==Some((f.value(),final(self).value())),
            None=>cursor::leave(old(self).value()) is None,
        }
    {
        let out=self.frames.pop();
        if out.is_some(){assert(self.value().stack =~= old(self).value().stack.drop_last());}
        proof {if let Some(f)=out {cursor::work::left(bodies(ms),old(self).value(),f.value(),self.value());}}
        out
    }
    pub fn restore(&mut self,ms:&Vec<Vec<WireSymbol>>,f:Frame)
        requires old(self).valid(ms), f.body<ms.len()
        ensures final(self).valid(ms), final(self).value()==cursor::restore(bodies(ms),old(self).value(),f.value()),
            final(self).remaining(ms)==old(self).remaining(ms)+f.remaining(ms)
    {
        self.resume(ms);
        let ghost k=self.value();
        self.frames.push(f);
        assert(self.value().stack =~= k.stack.push(f.value()));
        proof {cursor::work::restored(bodies(ms),old(self).value(),f.value());}
    }
    pub fn finished(&mut self,ms:&Vec<Vec<WireSymbol>>)->(r:bool)
        requires old(self).valid(ms)
        ensures r==cursor::finished(bodies(ms),old(self).value()), final(self).valid(ms)
    {self.resume(ms);assert(self.value().rest==old(self).value().rest) by {rest_resume(bodies(ms),old(self).value());}
        self.offset==self.line.len() && self.frames.is_empty()}
}

}
