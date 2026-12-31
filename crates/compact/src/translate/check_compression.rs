//! Check a proposed macro expansion against the original symbols and their
//! operand counts. Pair mining and the numbering of macros choose the plan.
#![allow(unexpected_cfgs)]
use crate::cursor::{self, Call};
use crate::format::Symbol;
#[cfg(all(feature = "verify", verus_keep_ghost))]
use holtrace_spec::compact::{compression as model, cursor as spec, wire};
#[cfg(feature = "verify")]
use vstd::prelude::*;

#[cfg_attr(feature = "verify", verus_verify)]
pub(crate) struct Candidate {
    pub macros: Vec<Vec<Symbol>>,
    pub expressions: Vec<Vec<Symbol>>,
}

#[cfg_attr(feature = "verify", verus_verify)]
#[derive(Default)]
pub(crate) struct Source {
    pub labels: Vec<Label>,
    pub ids: Vec<u32>,
    pub roots: Vec<u32>,
    pub pending: u64,
}

/// The original symbol at each node and the number of operands at that use.
#[cfg_attr(feature = "verify", verus_verify)]
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub(crate) struct Label {
    pub symbol: Symbol,
    pub operands: u32,
}

#[cfg_attr(feature = "verify", verus_verify)]
struct Suspended {
    frame: Call,
    pending: usize,
}

#[cfg(feature = "verify")]
verus! {
impl Label {
    pub(crate) open spec fn view(self) -> (wire::Symbol,nat) { (self.symbol.view(),self.operands as nat) }
}
impl Suspended {
    spec fn view(self) -> model::Suspended {model::Suspended{frame:self.frame.view(),pending:self.pending as nat}}
}
pub(crate) open spec fn source(ids:Seq<u32>, labels:Seq<Label>) -> model::Source {
    ids.map_values(|i:u32| labels[i as int].view())
}
pub(crate) open spec fn symbols(xs:Seq<Symbol>) -> wire::Symbols {xs.map_values(|x:Symbol| x.view())}
spec fn cursor_view(stack:Seq<Call>, rest:&[Symbol]) -> spec::Cursor {
    spec::Cursor{rest:symbols(rest@),..cursor::cursor(stack)}
}
spec fn initial(line:&[Symbol],ids:&[u32],labels:&[Label]) -> model::Position {
    model::Position{cursor:spec::start(symbols(line@)),source:source(ids@,labels@),pending:1,saved:seq![]}
}
spec fn position(stack:Seq<Call>,rest:&[Symbol],ids:&[u32],labels:&[Label],pos:usize,pending:usize,ss:Seq<Suspended>) -> model::Position {
    model::Position{cursor:cursor_view(stack,rest),source:source(ids@,labels@).skip(pos as int),pending:pending as nat,saved:saved(ss)}
}
spec fn saved(xs:Seq<Suspended>) -> Seq<model::Suspended> {
    xs.map_values(|x:Suspended| x.view())
}
}

#[cfg_attr(feature = "verify", verus_spec(r =>
    ensures r ==> spec::acyclic(cursor::bodies(ms))
))]
pub(super) fn ranks_ok(ms: &[Vec<Symbol>], ranks: &[u32]) -> bool {
    if ranks.len() != ms.len() {
        return false;
    }
    let mut i = 0;
    while i < ms.len() {
        #[cfg(all(feature = "verify", verus_keep_ghost_body))]
        invariant([verus_proof_expr!(i<=ms.len() && ranks.len()==ms.len() &&
            forall|a:int,j:int| 0<=a<i && 0<=j<ms@[a].len() && (#[trigger] ms@[a]@[j]).op as u8 == b'!'
            ==> ms@[a]@[j].number<ms.len() && ranks@[ms@[a]@[j].number as int]<ranks@[a])]);
        #[cfg(all(feature = "verify", verus_keep_ghost_body))]
        decreases((ms.len() - i,));
        let body = &ms[i];
        let mut j = 0;
        while j < body.len() {
            #[cfg(all(feature = "verify", verus_keep_ghost_body))]
            invariant([verus_proof_expr!(i<ms.len() && body==ms@[i as int] && ranks.len()==ms.len() && j<=body.len() &&
                forall|k:int| 0<=k<j && (#[trigger] body@[k]).op as u8==b'!' ==> body@[k].number<ms.len()
                && ranks@[body@[k].number as int]<ranks@[i as int])]);
            #[cfg(all(feature = "verify", verus_keep_ghost_body))]
            decreases((body.len() - j,));
            let x = body[j];
            let to = x.number as usize;
            if x.op.letter() == b'!' && (to >= ms.len() || ranks[to] >= ranks[i]) {
                return false;
            }
            j += 1;
        }
        i += 1;
    }
    #[cfg(feature = "verify")]
    proof! {
        let bs=cursor::bodies(ms);
        assert forall|a:int,j:int| 0<=a<bs.len() && 0<=j<bs[a].len() && (#[trigger] bs[a][j]).op==b'!'
            implies bs[a][j].number<bs.len() && ranks@[bs[a][j].number as int]<ranks@[a] by {
            assert(bs[a][j]==ms@[a]@[j].view());
        }
        model::calls_rank(bs,ranks@);
    }
    true
}

#[cfg_attr(feature = "verify", verus_verify)]
enum Event {
    Enter,
    Read(Symbol),
}

#[cfg_attr(feature="verify", verus_spec(r =>
    requires cursor::valid(ms,old(stack)@)
    ensures cursor::valid(ms,final(stack)@),
        match r {
            Some(Event::Enter) => model::event(cursor::bodies(ms),cursor_view(old(stack)@,old(rest)))
                == Some(model::Event::Entered(cursor_view(final(stack)@,final(rest)))),
            Some(Event::Read(x)) => model::event(cursor::bodies(ms),cursor_view(old(stack)@,old(rest)))
                == Some(model::Event::Read(x.view(),cursor_view(final(stack)@,final(rest)))),
            None => true,
        }
))]
fn event(ms: &[Vec<Symbol>], stack: &mut Vec<Call>, rest: &mut &[Symbol]) -> Option<Event> {
    #[cfg(feature = "verify")]
    proof! {
        let cs=cursor::cursor(old(stack)@);
        assert forall|i:int| 0<=i<cs.stack.len() implies (#[trigger] cs.stack[i]).body<cursor::bodies(ms).len() by {
            assert(cs.stack[i]==old(stack)@[i].view());
        }
        model::get_line(cursor::bodies(ms),cs,symbols(old(rest)@));
    }
    let x = match cursor::read(ms, stack) {
        Some(x) => {
            #[cfg(feature = "verify")]
            proof! {
                let k=cursor::cursor(stack@);
                assert(cursor_view(stack@,*rest)==(spec::Cursor{rest:symbols(old(rest)@),..k}));
                assert(spec::get(cursor::bodies(ms),cursor_view(old(stack)@,old(rest)))==Some((x.view(),cursor_view(stack@,*rest))));
            }
            x
        }
        None => {
            let (x, tail) = rest.split_first()?;
            *rest = tail;
            #[cfg(feature = "verify")]
            proof! {
                assert(cursor::cursor(stack@).stack =~= seq![]);
                assert(symbols(tail@)==symbols(old(rest)@).skip(1));
                assert(symbols(old(rest)@)[0]==x.view());
                assert(cursor_view(stack@,*rest)==spec::start(symbols(tail@)));
            }
            *x
        }
    };
    #[cfg(feature = "verify")]
    proof! {assert(spec::get(cursor::bodies(ms),cursor_view(old(stack)@,old(rest)))==Some((x.view(),cursor_view(stack@,*rest))));}
    #[cfg(feature = "verify")]
    proof_decl! { let ghost consumed=cursor_view(stack@,*rest); }
    if x.op.letter() == b'!' {
        if x.number as usize >= ms.len() {
            return None;
        }
        stack.push(Call { body: x.number, offset: 0 });
        #[cfg(feature = "verify")]
        proof! {
            assert(cursor::cursor(stack@).stack == cursor::cursor(stack@.drop_last()).stack.push(stack@.last().view()));
            assert(cursor_view(stack@,*rest).stack =~= consumed.stack.push(spec::Frame{body:x.number as nat,offset:0}));
            assert(cursor_view(stack@,*rest).rest==consumed.rest);
            assert(cursor_view(stack@,*rest)==(spec::Cursor{stack:consumed.stack.push(spec::Frame{body:x.number as nat,offset:0}),..consumed}));
        }
        Some(Event::Enter)
    } else {
        Some(Event::Read(x))
    }
}

#[cfg_attr(feature="verify", verus_spec(r =>
    requires spec::acyclic(cursor::bodies(ms)),
        forall|i:int| 0<=i<ids.len() ==> #[trigger] ids@[i] < labels.len()
    ensures r ==> exists|fuel:nat| #[trigger] model::reads(cursor::bodies(ms),spec::start(symbols(line@)),
            source(ids@,labels@),1,seq![],fuel)
))]
fn matches(ms: &[Vec<Symbol>], line: &[Symbol], ids: &[u32], labels: &[Label]) -> bool {
    let mut rest = line;
    let mut stack: Vec<Call> = vec![];
    let mut suspended: Vec<Suspended> = vec![];
    let mut pending = 1usize;
    let mut pos = 0usize;
    let mut steps = 0usize;
    #[cfg(feature = "verify")]
    proof! {
        assert(source(ids@,labels@).skip(0)==source(ids@,labels@));
        assert(stack@==seq![] && suspended@==seq![]);
        assert(cursor_view(stack@,rest).stack =~= seq![]);
        assert(saved(suspended@) =~= seq![]);
        assert(cursor_view(stack@,rest)==spec::start(symbols(line@)));
        assert(position(stack@,rest,ids,labels,pos,pending,suspended@)==initial(line,ids,labels));
    }
    while steps < usize::MAX {
        #[cfg(all(feature = "verify", verus_keep_ghost_body))]
        invariant([verus_proof_expr!(pos<=ids.len() && spec::acyclic(cursor::bodies(ms)) && cursor::valid(ms,stack@)
            && (forall|i:int|0<=i<suspended.len() ==> (#[trigger] suspended@[i]).frame.body < ms.len())
            && (forall|i:int|0<=i<ids.len() ==> #[trigger] ids@[i] < labels.len())
            && model::progress(cursor::bodies(ms),initial(line,ids,labels),
                position(stack@,rest,ids,labels,pos,pending,suspended@),steps as nat))]);
        #[cfg(all(feature = "verify", verus_keep_ghost_body))]
        decreases((usize::MAX - steps,));
        #[cfg(feature = "verify")]
        proof_decl! { let ghost before=position(stack@,rest,ids,labels,pos,pending,suspended@); }
        steps += 1;
        if pending == 0 {
            if let Some(f) = suspended.pop() {
                #[cfg(feature = "verify")]
                proof! {
                    model::resume_rest(cursor::bodies(ms),cursor::cursor(stack@),rest@.map_values(|x:Symbol|x.view()));
                    assert(saved(suspended@.push(f)).drop_last()==saved(suspended@));
                }
                cursor::restore(ms, &mut stack, f.frame);
                pending = f.pending;
                #[cfg(feature = "verify")]
                proof! {assert(saved(suspended@)==before.saved.drop_last());}
                #[cfg(feature = "verify")]
                proof! {
                    assert(cursor_view(stack@,rest)==spec::restore(cursor::bodies(ms),before.cursor,f.frame.view()));
                    assert(model::advancing(cursor::bodies(ms),before,position(stack@,rest,ids,labels,pos,pending,suspended@)));
                }
            } else {
                #[cfg(feature = "verify")]
                proof! {model::resume_rest(cursor::bodies(ms),cursor::cursor(stack@),rest@.map_values(|x:Symbol|x.view()));}
                if pos != ids.len() || !rest.is_empty() || cursor::resume(ms, &mut stack) {
                    return false;
                }
                #[cfg(feature = "verify")]
                proof! {
                    assert(spec::resume(cursor::bodies(ms),before.cursor).stack =~= seq![]);
                    assert(spec::finished(cursor::bodies(ms),before.cursor));
                    assert(model::succeeds(cursor::bodies(ms),before,1));
                    assert(model::succeeds(cursor::bodies(ms),initial(line,ids,labels),steps as nat));
                    assert(model::reads(cursor::bodies(ms),spec::start(symbols(line@)),source(ids@,labels@),1,seq![],steps as nat));
                }
                return true;
            }
        } else {
            match event(ms, &mut stack, &mut rest) {
                None => return false,
                Some(Event::Enter) => {
                    #[cfg(feature = "verify")]
                    proof! {assert(model::advancing(cursor::bodies(ms),before,position(stack@,rest,ids,labels,pos,pending,suspended@)));}
                }
                Some(Event::Read(x)) if x.op.letter() == b'?' => {
                    #[cfg(feature = "verify")]
                    proof_decl! {let ghost before_leave=cursor_view(stack@,rest);}
                    #[cfg(feature = "verify")]
                    proof_decl! {let ghost old_stack=stack@;}
                    let Some(frame) = cursor::leave(&mut stack) else { return false };
                    let f = Suspended { frame, pending: pending - 1 };
                    #[cfg(feature = "verify")]
                    proof! {
                        assert(spec::leave(cursor::cursor(old_stack))==Some((frame.view(),cursor::cursor(stack@))));
                        assert(cursor::cursor(old_stack).stack.len()>0);
                        assert(cursor::cursor(stack@).stack==cursor::cursor(old_stack).stack.drop_last());
                        assert(before_leave.stack==cursor::cursor(old_stack).stack);
                        assert(frame.body < ms.len());
                        assert forall|j:int|0<=j<stack.len() implies (#[trigger] stack@[j]).body < ms.len() by {
                            assert(cursor::cursor(stack@).stack[j]==stack@[j].view());
                            assert(cursor::cursor(stack@).stack[j]==cursor::cursor(old_stack).stack[j]);
                            assert(old_stack[j].view()==cursor::cursor(old_stack).stack[j]);
                        }
                        assert(spec::leave(before_leave)==Some((frame.view(),cursor_view(stack@,rest))));
                    }
                    suspended.push(f);
                    pending = 1;
                    #[cfg(feature = "verify")]
                    proof! {
                        assert(saved(suspended@)==saved(suspended@.drop_last()).push(f.view()));
                        assert(model::event(cursor::bodies(ms),before.cursor)==Some(model::Event::Read(x.view(),before_leave)));
                        assert(spec::leave(before_leave)==Some((frame.view(),cursor_view(stack@,rest))));
                        assert(f.view()==(model::Suspended{frame:frame.view(),pending:(before.pending-1) as nat}));
                        assert(saved(suspended@)==before.saved.push(f.view()));
                        assert(model::advancing(cursor::bodies(ms),before,position(stack@,rest,ids,labels,pos,pending,suspended@)));
                    }
                }
                Some(Event::Read(x)) => {
                    if pos >= ids.len() {
                        return false;
                    }
                    let want = labels[ids[pos] as usize];
                    if x.op.letter() != want.symbol.op.letter() || x.number != want.symbol.number {
                        return false;
                    }
                    let Some(n) = (pending - 1).checked_add(want.operands as usize) else {
                        return false;
                    };
                    #[cfg(feature = "verify")]
                    proof! {assert(source(ids@,labels@).skip(pos as int).skip(1)==source(ids@,labels@).skip(pos+1));}
                    #[cfg(feature = "verify")]
                    proof! {assert(source(ids@,labels@)[pos as int].0==x.view());}
                    pos += 1;
                    pending = n;
                    #[cfg(feature = "verify")]
                    proof! {assert(model::advancing(cursor::bodies(ms),before,position(stack@,rest,ids,labels,pos,pending,suspended@)));}
                }
            }
        }
        #[cfg(feature = "verify")]
        proof! {
            let after=position(stack@,rest,ids,labels,pos,pending,suspended@);
            model::transitive(cursor::bodies(ms),initial(line,ids,labels),before,after,(steps-1) as nat);
        }
    }
    false
}

#[cfg(feature = "verify")]
verus! {
impl Source {
    #[verifier::opaque]
    pub(super) open spec fn valid(&self) -> bool {
        self.labels.len() <= self.ids.len() && self.pending <= self.ids.len() * u32::MAX
        && (self.ids.len()==0 ==> self.pending==0)
        && (self.roots.len()==0 ==> self.ids.len()==0)
        && (self.roots.len()>0 ==> self.roots@[0]==0)
        && (forall|i:int| 0<=i<self.roots.len() ==> (#[trigger] self.roots@[i]) < self.ids.len()
            && (i==0 || self.roots@[i-1]<self.roots@[i]))
        && (forall|i:int| 0<=i<self.ids.len() ==> (#[trigger] self.ids@[i])<self.labels.len())
    }
    pub(super) open spec fn all(&self) -> model::Source {source(self.ids@,self.labels@)}
    #[verifier::opaque]
    pub(crate) open spec fn line(&self,i:int) -> model::Source {
        let end=if i+1<self.roots.len() {self.roots@[i+1] as int} else {self.ids.len() as int};
        source(self.ids@.subrange(self.roots@[i] as int,end),self.labels@)
    }
}

}

#[cfg_attr(feature="verify",verus_spec(r =>
    requires spec::acyclic(cursor::bodies(ms)), forall|i:int| 0<=i<ids.len() ==> #[trigger] ids@[i]<labels.len()
    ensures r ==> model::same_line(cursor::bodies(ms),symbols(xs@),source(ids@,labels@))
))]
fn same_line(ms: &[Vec<Symbol>], xs: &[Symbol], ids: &[u32], labels: &[Label]) -> bool {
    #[cfg(feature = "verify")]
    proof! {reveal(model::same_line);}
    if !ms.is_empty() {
        return matches(ms, xs, ids, labels);
    }
    if ids.len() != xs.len() {
        return false;
    }
    let mut j = 0;
    while j < ids.len() {
        #[cfg(all(feature = "verify", verus_keep_ghost_body))]
        invariant([verus_proof_expr!(j<=ids.len() && xs.len()==ids.len()
            && (forall|k:int|0<=k<ids.len() ==> #[trigger] ids@[k]<labels.len())
            && (forall|k:int|0<=k<j ==> (#[trigger] xs@[k]).view()==labels@[ids@[k] as int].symbol.view()))]);
        #[cfg(all(feature = "verify", verus_keep_ghost_body))]
        decreases((ids.len() - j,));
        let x = xs[j];
        let y = labels[ids[j] as usize].symbol;
        if x.op.letter() != y.op.letter() || x.number != y.number {
            return false;
        }
        j += 1;
    }
    #[cfg(feature = "verify")]
    proof! {assert(symbols(xs@)==model::uncompressed(source(ids@,labels@)));}
    true
}

#[cfg_attr(feature="verify",verus_spec(r =>
    requires src.valid(), i<src.roots.len(), i<proposal.expressions.len(), spec::acyclic(proposal.bodies())
    ensures r ==> proposal.line_matches(src,i as int)
))]
fn accepted_line(src: &Source, proposal: &Candidate, i: usize) -> bool {
    #[cfg(feature = "verify")]
    proof! {reveal(Source::valid); reveal(Source::line);}
    let start = src.roots[i] as usize;
    let end = if i + 1 < src.roots.len() { src.roots[i + 1] as usize } else { src.ids.len() };
    let ids = &src.ids[start..end];
    let xs = &proposal.expressions[i];
    #[cfg(feature = "verify")]
    proof! {
        assert forall|j:int|0<=j<ids.len() implies #[trigger] ids@[j]<src.labels.len() by {assert(ids@[j]==src.ids@[start+j]);}
    }
    if !same_line(&proposal.macros, xs, ids, &src.labels) {
        return false;
    }
    #[cfg(feature = "verify")]
    proof! {
        assert(source(ids@,src.labels@)==src.line(i as int));
        assert(proposal.line_matches(src,i as int)) by {reveal(Candidate::line_matches);}
    }
    true
}

#[cfg_attr(feature="verify",verus_spec(r => requires src.valid() ensures r ==> proposal.preserves(src)))]
fn accepted(src: &Source, proposal: &Candidate, ranks: &[u32]) -> bool {
    if proposal.expressions.len() != src.roots.len() || !ranks_ok(&proposal.macros, ranks) {
        return false;
    }
    let mut i = 0;
    while i < src.roots.len() {
        #[cfg(all(feature = "verify", verus_keep_ghost_body))]
        invariant([verus_proof_expr!(i<=src.roots.len() && src.valid() && proposal.expressions.len()==src.roots.len()
            && spec::acyclic(proposal.bodies())
            && (forall|j:int|0<=j<i ==> #[trigger] proposal.line_matches(src,j)))]);
        #[cfg(all(feature = "verify", verus_keep_ghost_body))]
        decreases((src.roots.len() - i,));
        if !accepted_line(src, proposal, i) {
            return false;
        }
        i += 1;
    }
    true
}

#[cfg_attr(feature="verify",verus_spec(r =>
    requires forall|i:int|0<=i<ids.len() ==> #[trigger] ids@[i]<labels.len()
    ensures symbols(r@)==model::uncompressed(source(ids@,labels@))
))]
fn original_symbols(ids: &[u32], labels: &[Label]) -> Vec<Symbol> {
    let mut out = Vec::with_capacity(ids.len());
    let mut j = 0;
    while j < ids.len() {
        #[cfg(all(feature = "verify", verus_keep_ghost_body))]
        invariant([verus_proof_expr!(j<=ids.len() && out.len()==j
            && (forall|i:int|0<=i<ids.len() ==> #[trigger] ids@[i]<labels.len())
            && (forall|i:int|0<=i<j ==> (#[trigger] out@[i]).view()==labels@[ids@[i] as int].symbol.view()))]);
        #[cfg(all(feature = "verify", verus_keep_ghost_body))]
        decreases((ids.len() - j,));
        out.push(labels[ids[j] as usize].symbol);
        j += 1;
    }
    #[cfg(feature = "verify")]
    proof! {assert(symbols(out@)==model::uncompressed(source(ids@,labels@)));}
    out
}

#[cfg_attr(feature="verify",verus_spec(r =>
    requires src.valid(),i<src.roots.len()
    ensures symbols(r@)==model::uncompressed(src.line(i as int))
))]
fn original_line(src: &Source, i: usize) -> Vec<Symbol> {
    #[cfg(feature = "verify")]
    proof! {reveal(Source::valid); reveal(Source::line);}
    let start = src.roots[i] as usize;
    let end = if i + 1 < src.roots.len() { src.roots[i + 1] as usize } else { src.ids.len() };
    let ids = &src.ids[start..end];
    #[cfg(feature = "verify")]
    proof! {
        assert forall|j:int|0<=j<ids.len() implies #[trigger] ids@[j]<src.labels.len() by {assert(ids@[j]==src.ids@[start+j]);}
        assert(source(ids@,src.labels@)==src.line(i as int));
    }
    original_symbols(ids, &src.labels)
}

impl Source {
    #[cfg_attr(feature="verify",verus_spec(r => ensures r ==> self.valid()))]
    pub(super) fn valid_input(&self) -> bool {
        #[cfg(feature = "verify")]
        proof! {reveal(Source::valid);}
        let n = self.ids.len();
        if self.labels.len() > n || n > u32::MAX as usize || self.pending > (n as u64) * (u32::MAX as u64) {
            return false;
        }
        if self.roots.is_empty() {
            if n != 0 {
                return false;
            }
        } else if self.roots[0] != 0 {
            return false;
        }
        let mut i = 0;
        while i < self.roots.len() {
            #[cfg(all(feature = "verify", verus_keep_ghost_body))]
            invariant([verus_proof_expr!(i<=self.roots.len() && n==self.ids.len() &&
                forall|j:int|0<=j<i ==> (#[trigger] self.roots@[j])<n && (j==0 || self.roots@[j-1]<self.roots@[j]))]);
            #[cfg(all(feature = "verify", verus_keep_ghost_body))]
            decreases((self.roots.len() - i,));
            let r = self.roots[i];
            if r as usize >= n || (i > 0 && self.roots[i - 1] >= r) {
                return false;
            }
            #[cfg(feature = "verify")]
            proof! {
                assert forall|j: int| 0 <= j <= i implies (#[trigger] self.roots@[j]) < n
                    && (j == 0 || self.roots@[j-1] < self.roots@[j]) by {
                    if j == i { assert(self.roots@[j] == r); }
                }
            }
            i += 1;
        }
        let mut i = 0;
        while i < n {
            #[cfg(all(feature = "verify", verus_keep_ghost_body))]
            invariant([
                verus_proof_expr!(i<=n && n==self.ids.len() && forall|j:int|0<=j<i ==> (#[trigger] self.ids@[j])<self.labels.len()),
            ]);
            #[cfg(all(feature = "verify", verus_keep_ghost_body))]
            decreases((n - i,));
            if self.ids[i] as usize >= self.labels.len() {
                return false;
            }
            i += 1;
        }
        true
    }

    #[cfg_attr(feature="verify",verus_spec(r =>
        requires old(self).valid(), old(self).ids.len()<u32::MAX
        ensures final(self).valid(), final(self).all()==old(self).all().push(l.view()),
            final(self).roots@==if old(self).pending==0 {old(self).roots@.push(old(self).ids.len() as u32)} else {old(self).roots@},
            final(self).pending==if old(self).pending==0 {l.operands as int} else {old(self).pending-1+l.operands},
            final(self).labels@[r as int].view()==l.view()
    ))]
    pub(super) fn append(&mut self, l: Label, hint: u32) -> u32 {
        #[cfg(feature = "verify")]
        proof! { reveal(Source::valid); }
        let reuse_label = if (hint as usize) < self.labels.len() {
            let previous = self.labels[hint as usize];
            previous.symbol.op.letter() == l.symbol.op.letter()
                && previous.symbol.number == l.symbol.number
                && previous.operands == l.operands
        } else {
            false
        };
        let id = if reuse_label {
            hint
        } else {
            let new = self.labels.len() as u32;
            self.labels.push(l);
            new
        };
        let pos = self.ids.len();
        if self.pending == 0 {
            self.roots.push(pos as u32);
        } else {
            self.pending -= 1;
        }
        self.pending += l.operands as u64;
        self.ids.push(id);
        #[cfg(feature = "verify")]
        proof! {
            assert forall|i:int| 0<=i<self.ids.len() implies (#[trigger] self.ids@[i])<self.labels.len() by {
                if i<pos { assert(self.ids@[i]==old(self).ids@[i]); }
            }
            assert forall|i:int| 0<=i<pos implies self.all()[i]==old(self).all()[i] by {
                assert(self.labels@[self.ids@[i] as int] == old(self).labels@[old(self).ids@[i] as int]);
            }
            assert(self.all() == old(self).all().push(l.view()));
            assert forall|i:int| 0<=i<self.roots.len() implies (#[trigger] self.roots@[i])<self.ids.len()
                    && (i==0 || self.roots@[i-1]<self.roots@[i]) by {
                if i<old(self).roots.len() {assert(self.roots@[i]==old(self).roots@[i]);}
                else if i>0 {assert(self.roots@[i-1]==old(self).roots@[i-1]);}
            }
        }
        id
    }
}

#[cfg_attr(feature="verify",verus_spec(r => requires src.valid() ensures r.preserves(src)))]
pub(super) fn checked(src: &Source, proposal: Candidate, ranks: &[u32]) -> Candidate {
    {
        // Release a rejected plan before reconstructing the original lines.
        let plan = proposal;
        if accepted(src, &plan, ranks) {
            return plan;
        }
    }
    let mut expressions: Vec<Vec<Symbol>> = Vec::with_capacity(src.roots.len());
    let mut i = 0;
    while i < src.roots.len() {
        #[cfg(all(feature = "verify", verus_keep_ghost_body))]
        invariant([verus_proof_expr!(i==expressions.len() && i<=src.roots.len() && src.valid()
            && forall|j:int|0<=j<i ==> (#[trigger] expressions@[j])@.map_values(|x:Symbol|x.view())==model::uncompressed(src.line(j)))]);
        #[cfg(all(feature = "verify", verus_keep_ghost_body))]
        decreases((src.roots.len() - i,));
        let out = original_line(src, i);
        expressions.push(out);
        i += 1;
    }
    let result = Candidate { macros: vec![], expressions };
    #[cfg(feature = "verify")]
    proof! {
        model::calls_rank(result.bodies(),seq![]);
        assert forall|j:int|0<=j<result.expressions.len() implies #[trigger] result.line_matches(src,j) by {
            reveal(Candidate::line_matches); reveal(model::same_line);
        }
    }
    result
}
