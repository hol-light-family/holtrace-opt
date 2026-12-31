//! Text of a valid trace's declarations and selected theorems.
//! Successful writes follow `holtrace_spec::presentation::report`. Rust
//! supplies the output stream. Both wire formats use printable ASCII names.
mod notation;
mod generic;
mod signature;
mod types;
mod numbers;
mod forms;
mod render;
mod report;
use crate::kernel::arena::Arena;
use crate::kernel::replay::Tab;
use crate::kernel::rules::Eng;
use std::collections::{HashMap, HashSet};
use std::io::{self, Write};
use vstd::prelude::*;

vstd::prelude::verus! {
/// A trace whose inferences are all right.
pub struct Valid {
    pub(crate) e: Eng,
    pub(crate) tab: Tab,
}
}

verus! {
impl Valid {
    pub open spec fn report(&self,names:Seq<String>)->Seq<char> {
        holtrace_spec::presentation::report::wire_report(self.state(),crate::spec::name_bytes(names))
    }

    /// Writes the declarations, selected theorems and summary to the stream.
    pub fn write<W:Write>(&self,names:&[String],out:&mut W)->(r:io::Result<()>)
        ensures r is Ok ==> crate::spec::report::written(*old(out),*final(out),self.report(names@))
    {
        use report::Output;
        hide(holtrace_spec::presentation::report::report);
        proof {report::wire_labels();}
        let ghost initial=*out;
        let mut stream=report::Stream{out,initial:Ghost(initial),events:Ghost(Seq::empty())};
        let r=report::write(self,names,&mut stream);
        proof {
            if r is Ok {
                report::finish(&stream);
                assert(stream.text()==self.report(names@));
                assert(stream.wf());
                assert(crate::spec::report::written(initial,*stream.out,self.report(names@)));
            }
        }
        r
    }
}
}

vstd::prelude::verus! {
pub struct Show<'a> {
    a: &'a Arena,
    /// the names of types
    types: HashSet<u32>,
    /// the general type of each constant
    generic: HashMap<u32, u32>,
    state: vstd::prelude::Ghost<holtrace_spec::trace::state::St>,
}
}

impl<'a> Show<'a> {
    pub fn new(a: &'a Arena, t: &Tab) -> Show<'a> {
        Self::signature(a,t)
    }
    pub fn statement(&self, t: u32) -> String {
        render::statement_text(self,t)
    }
}
