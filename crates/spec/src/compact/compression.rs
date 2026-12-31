//! Proof that macros preserve expressions. The writer replaces a frequent pair of
//! symbols, or macro calls, by a new macro, and repeats this. Expanding the macros
//! gives the original symbols.
use super::wire::{Symbol, Symbols};
use vstd::prelude::*;

verus! {

/// A symbol, or a place for an argument
pub enum Token { Emit(Symbol), Operand }
/// The body of a macro
pub type Pattern = Seq<Token>;

/// The number of arguments
pub open spec fn arity(p: Pattern) -> nat
    decreases p.len()
{
    if p.len()==0 { 0 } else { (if p[0] is Operand { 1nat } else { 0nat }) + arity(p.skip(1)) }
}

/// Each hole reads the next complete operand from the caller.
pub open spec fn expand(p: Pattern, args: Seq<Symbols>) -> Symbols
    decreases p.len()
{
    if p.len()==0 { seq![] } else {
        match p[0] {
            Token::Emit(x) => seq![x]+expand(p.skip(1),args),
            Token::Operand => args[0]+expand(p.skip(1),args.skip(1)),
        }
    }
}

/// The body for a macro `outer` whose argument `index` is a call of `inner`
pub open spec fn factor(outer: Pattern, index: nat, inner: Pattern) -> Pattern
    decreases outer.len()
{
    if outer.len()==0 { seq![] } else {
        match outer[0] {
            Token::Operand if index==0 => inner+outer.skip(1),
            Token::Operand => seq![Token::Operand]+factor(outer.skip(1),(index-1) as nat,inner),
            Token::Emit(x) => seq![Token::Emit(x)]+factor(outer.skip(1),index,inner),
        }
    }
}

/// The printer omits a suffix of argument markers. Once a macro body
/// ends, those operands already follow the call in the caller's input.
pub open spec fn explicit(p: Pattern) -> Pattern
    decreases p.len()
{
    if p.len()>0 && p.last() is Operand { explicit(p.drop_last()) } else { p }
}

/// The arguments, one after the other
pub open spec fn flatten(args:Seq<Symbols>) -> Symbols
    decreases args.len()
{
    if args.len()==0 { seq![] } else { args[0]+flatten(args.skip(1)) }
}

pub open spec fn splice<A>(xs: Seq<A>, at: int, ys: Seq<A>) -> Seq<A> {
    xs.take(at) + ys + xs.skip(at+1)
}

proof fn sequential(p:Pattern, q:Pattern, args:Seq<Symbols>)
    requires arity(p)+arity(q)==args.len()
    ensures expand(p+q,args)==expand(p,args.take(arity(p) as int))+expand(q,args.skip(arity(p) as int))
    decreases p.len()
{
    if p.len()==0 { assert(p+q==q); assert(args.skip(0)==args); } else {
        assert((p+q).skip(1)==p.skip(1)+q);
        if p[0] is Operand {
            sequential(p.skip(1),q,args.skip(1));
            assert(args.skip(1).take(arity(p.skip(1)) as int)==args.take(arity(p) as int).skip(1));
            assert(args.skip(1).skip(arity(p.skip(1)) as int)==args.skip(arity(p) as int));
        } else { sequential(p.skip(1),q,args); }
    }
}

proof fn joined_arity(p:Pattern,q:Pattern)
    ensures arity(p+q)==arity(p)+arity(q)
    decreases p.len()
{
    if p.len()==0 { assert(p+q==q); } else {
        assert((p+q).skip(1)==p.skip(1)+q); joined_arity(p.skip(1),q);
    }
}

proof fn flatten_last(args:Seq<Symbols>)
    requires args.len()>0
    ensures flatten(args)==flatten(args.drop_last())+args.last()
    decreases args.len()
{
    if args.len()==1 { assert(args.drop_last()==seq![]); assert(args.skip(1)==seq![]); }
    else {
        flatten_last(args.skip(1)); assert(args.skip(1).drop_last()==args.drop_last().skip(1));
        assert(args.skip(1).last()==args.last());
    }
}

pub proof fn implicit_arguments(p:Pattern, args:Seq<Symbols>)
    requires arity(p)==args.len()
    ensures arity(explicit(p))<=args.len(),
        expand(p,args)==expand(explicit(p),args.take(arity(explicit(p)) as int))
            + flatten(args.skip(arity(explicit(p)) as int))
    decreases p.len()
{
    if p.len()>0 && p.last() is Operand {
        let q=p.drop_last();
        let last=seq![Token::Operand];
        assert(p==q+last);
        assert(last[0]==Token::Operand && last.skip(1)==seq![]);
        assert(arity(last)==1) by { reveal_with_fuel(arity,2); }
        joined_arity(q,last);
        assert(arity(q)+1==args.len());
        sequential(q,last,args);
        assert(args.take(arity(q) as int)==args.drop_last());
        assert(args.skip(arity(q) as int)==seq![args.last()]);
        assert(last.len()==1);
        assert(expand(last,args.skip(arity(q) as int)) == args.last()) by { reveal_with_fuel(expand,2); }
        implicit_arguments(q,args.drop_last());
        let i=arity(explicit(q)) as int;
        assert(args.drop_last().take(i)==args.take(i));
        assert(args.skip(i).drop_last()==args.drop_last().skip(i));
        assert(args.skip(i).last()==args.last());
        flatten_last(args.skip(i));
    } else { assert(args.take(args.len() as int)==args && args.skip(args.len() as int)==seq![]); }
}

/// Fusing a parent with its selected child replaces exactly one caller
/// operand by the child's operands, including a child with no operands.
pub proof fn factor_preserves(outer:Pattern, i:nat, inner:Pattern, args:Seq<Symbols>, middle:Seq<Symbols>)
    requires arity(outer)==args.len(), i<args.len(), arity(inner)==middle.len(), args[i as int]==expand(inner,middle)
    ensures arity(factor(outer,i,inner))==args.len()-1+middle.len(),
        expand(factor(outer,i,inner),splice(args,i as int,middle))==expand(outer,args)
    decreases outer.len()
{
    let tail=outer.skip(1);
    let fused=splice(args,i as int,middle);
    if outer[0] is Operand {
        if i==0 {
            joined_arity(inner,tail);
            assert(fused==middle+args.skip(1));
            assert(fused.take(middle.len() as int)==middle && fused.skip(middle.len() as int)==args.skip(1));
            sequential(inner,tail,fused);
        } else {
            assert(fused.skip(1)==splice(args.skip(1),i-1,middle));
            assert(args.skip(1)[i-1]==args[i as int]);
            factor_preserves(tail,(i-1) as nat,inner,args.skip(1),middle);
            assert(factor(outer,i,inner).skip(1)==factor(tail,(i-1) as nat,inner));
        }
    } else {
        factor_preserves(tail,i,inner,args,middle);
        assert(factor(outer,i,inner).skip(1)==factor(tail,i,inner));
    }
}

/// The forest's pair table numbers new labels after the original symbols.
pub struct PairRule { pub outer: nat, pub at: nat, pub inner: nat }

pub open spec fn holes(n:nat) -> Pattern
    decreases n
{
    if n==0 {seq![]} else {seq![Token::Operand]+holes((n-1) as nat)}
}

pub open spec fn dictionary(plain: Seq<(Symbol,nat)>, rules: Seq<PairRule>) -> Option<Seq<Pattern>>
    decreases rules.len()
{
    if rules.len()==0 {
        Some(plain.map_values(|p:(Symbol,nat)| seq![Token::Emit(p.0)] + holes(p.1)))
    } else {
        let r=rules.last();
        match dictionary(plain,rules.drop_last()) {
            Some(ds) if r.outer < ds.len() && r.inner < ds.len() && r.at < arity(ds[r.outer as int]) =>
                Some(ds.push(factor(ds[r.outer as int],r.at,ds[r.inner as int]))),
            _ => None,
        }
    }
}

pub enum Tree { Call(nat,Seq<Tree>) }

pub open spec fn children(ds: Seq<Pattern>, t:Tree) -> Seq<Symbols>
    decreases t, 0nat
{
    let ts=t->Call_1;
    Seq::new(ts.len(), |i:int| if 0<=i<ts.len() {yield_of(ds,ts[i])} else {seq![]})
}

pub open spec fn yield_of(ds: Seq<Pattern>, t: Tree) -> Symbols
    decreases t, 1nat
{
    expand(ds[t->Call_0 as int], children(ds,t))
}

pub open spec fn tree_ok(ds: Seq<Pattern>, t:Tree) -> bool
    decreases t
{
    let ts=t->Call_1;
    t->Call_0 < ds.len() && arity(ds[t->Call_0 as int])==ts.len() &&
        forall|i:int| 0<=i<ts.len() ==> tree_ok(ds,#[trigger] ts[i])
}

pub proof fn existing(ds:Seq<Pattern>, p:Pattern, t:Tree)
    requires tree_ok(ds,t)
    ensures tree_ok(ds.push(p),t), yield_of(ds.push(p),t)==yield_of(ds,t)
    decreases t
{
    let ts=t->Call_1;
    assert forall|i:int| 0<=i<ts.len() implies tree_ok(ds.push(p),#[trigger] ts[i]) &&
        yield_of(ds.push(p),ts[i])==yield_of(ds,ts[i]) by {existing(ds,p,ts[i]);}
    assert(children(ds.push(p),t)==children(ds,t));
}

pub open spec fn replacement(t:Tree, label:nat, r:PairRule) -> Tree {
    let ts=t->Call_1;
    Tree::Call(label, splice(ts,r.at as int,ts[r.at as int]->Call_1))
}

/// An occurrence chosen for fusion, or an unchanged tree.
pub enum Change { Keep, Fuse, Below(nat, Box<Change>), Then(Box<Change>,Box<Change>) }

pub open spec fn revise(ds:Seq<Pattern>, t:Tree, r:PairRule, how:Change) -> Option<Tree>
    decreases how
{
    let ts=t->Call_1;
    match how {
        Change::Keep => Some(t),
        Change::Fuse if t->Call_0==r.outer && r.at<ts.len() && ts[r.at as int]->Call_0==r.inner =>
            Some(replacement(t,ds.len(),r)),
        Change::Below(i,sub) if i<ts.len() => match revise(ds,ts[i as int],r,*sub) {
            Some(x) => Some(Tree::Call(t->Call_0,ts.update(i as int,x))), None => None,
        },
        Change::Then(first,second) => match revise(ds,t,r,*first) {
            Some(x) => revise(ds,x,r,*second), None => None,
        },
        _ => None,
    }
}

proof fn batch_preserves(ds:Seq<Pattern>, t:Tree, r:PairRule, how:Change)
    requires r.outer<ds.len(), r.inner<ds.len(), r.at<arity(ds[r.outer as int]),
        tree_ok(ds.push(factor(ds[r.outer as int],r.at,ds[r.inner as int])),t), revise(ds,t,r,how) is Some
    ensures ({
        let more=ds.push(factor(ds[r.outer as int],r.at,ds[r.inner as int]));
        let u=revise(ds,t,r,how)->Some_0;
        tree_ok(more,u) && yield_of(more,u)==yield_of(more,t)
    })
    decreases how
{
    let added=factor(ds[r.outer as int],r.at,ds[r.inner as int]);
    let more=ds.push(added);
    let ts=t->Call_1;
    let u=revise(ds,t,r,how)->Some_0;
    match how {
        Change::Keep => {},
        Change::Fuse => {
            let inner=ts[r.at as int];
            assert(tree_ok(more,inner));
            factor_preserves(ds[r.outer as int],r.at,ds[r.inner as int],children(more,t),children(more,inner));
            let ys=splice(children(more,t),r.at as int,children(more,inner));
            assert forall|j:int| 0<=j<u->Call_1.len() implies tree_ok(more,#[trigger] u->Call_1[j])
                    && yield_of(more,u->Call_1[j])==ys[j] by {
                if j<r.at { assert(u->Call_1[j]==ts[j] && ys[j]==children(more,t)[j]); }
                else if j<r.at+inner->Call_1.len() {
                    let k=j-r.at;
                    assert(u->Call_1[j]==inner->Call_1[k] && ys[j]==children(more,inner)[k]);
                } else {
                    let k=j-inner->Call_1.len()+1;
                    assert(u->Call_1[j]==ts[k] && ys[j]==children(more,t)[k]);
                }
            }
            assert(children(more,u)==ys);
        },
        Change::Below(i,sub) => {
            batch_preserves(ds,ts[i as int],r,*sub);
            assert forall|j:int| 0<=j<ts.len() implies tree_ok(more,#[trigger] u->Call_1[j])
                    && yield_of(more,u->Call_1[j])==yield_of(more,ts[j]) by {
                if j!=i { assert(u->Call_1[j]==ts[j]); }
            }
            assert(children(more,u)==children(more,t));
        },
        Change::Then(first,second) => {
            batch_preserves(ds,t,r,*first);
            batch_preserves(ds,revise(ds,t,r,*first)->Some_0,r,*second);
        },
    }
}

pub proof fn revise_preserves(ds:Seq<Pattern>, t:Tree, r:PairRule, how:Change)
    requires tree_ok(ds,t), r.outer<ds.len(), r.inner<ds.len(), r.at<arity(ds[r.outer as int]),
        revise(ds,t,r,how) is Some
    ensures ({
        let more=ds.push(factor(ds[r.outer as int],r.at,ds[r.inner as int]));
        let u=revise(ds,t,r,how)->Some_0;
        tree_ok(more,u) && yield_of(more,u)==yield_of(ds,t)
    })
{
    existing(ds,factor(ds[r.outer as int],r.at,ds[r.inner as int]),t);
    batch_preserves(ds,t,r,how);
}

pub struct Stage { pub rule:PairRule, pub change:Change }

pub open spec fn mine(ds:Seq<Pattern>, t:Tree, steps:Seq<Stage>) -> Option<(Seq<Pattern>,Tree)>
    decreases steps.len()
{
    if steps.len()==0 {Some((ds,t))} else {
        let step=steps[0];
        let r=step.rule;
        if r.outer>=ds.len() || r.inner>=ds.len() || r.at>=arity(ds[r.outer as int]) {None}
        else {
            match revise(ds,t,r,step.change) {
                Some(u) => mine(ds.push(factor(ds[r.outer as int],r.at,ds[r.inner as int])),u,steps.skip(1)),
                None => None,
            }
        }
    }
}

pub proof fn mining_preserves(ds:Seq<Pattern>, t:Tree, steps:Seq<Stage>)
    requires tree_ok(ds,t)
    ensures match mine(ds,t,steps) {
        Some((more,u)) => tree_ok(more,u) && yield_of(more,u)==yield_of(ds,t), None => true,
    }
    decreases steps.len()
{
    if steps.len()>0 {
        let q=steps[0];
        let r=q.rule;
        if r.outer<ds.len() && r.inner<ds.len() && r.at<arity(ds[r.outer as int]) {
            if let Some(u)=revise(ds,t,r,q.change) {
                revise_preserves(ds,t,r,q.change);
                mining_preserves(ds.push(factor(ds[r.outer as int],r.at,ds[r.inner as int])),u,steps.skip(1));
            }
        }
    }
}

pub proof fn extracted_dictionary(plain:Seq<(Symbol,nat)>, rules:Seq<PairRule>, ds:Seq<Pattern>,
    t:Tree, steps:Seq<Stage>)
    requires dictionary(plain,rules)==Some(ds), tree_ok(ds,t)
    ensures match mine(ds,t,steps) {
        Some((more,u)) => dictionary(plain,rules+steps.map_values(|s:Stage| s.rule))==Some(more)
            && tree_ok(more,u) && yield_of(more,u)==yield_of(ds,t),
        None => true,
    }
    decreases steps.len()
{
    mining_preserves(ds,t,steps);
    if steps.len()==0 {assert(rules+steps.map_values(|s:Stage| s.rule)==rules);}
    else {
        let q=steps[0];
        let r=q.rule;
        if r.outer<ds.len() && r.inner<ds.len() && r.at<arity(ds[r.outer as int]) {
            if let Some(u)=revise(ds,t,r,q.change) {
                let added=factor(ds[r.outer as int],r.at,ds[r.inner as int]);
                assert(rules.push(r).drop_last()==rules);
                revise_preserves(ds,t,r,q.change);
                extracted_dictionary(plain,rules.push(r),ds.push(added),u,steps.skip(1));
                assert(rules.push(r)+steps.skip(1).map_values(|s:Stage| s.rule)
                    == rules+steps.map_values(|s:Stage| s.rule));
            }
        }
    }
}

// The replay stack and input line are the same cursor used by compact proof
// evaluation. An argument marker suspends a macro for exactly one complete
// source operand, whose dynamic arity was supplied by the proof writer.
pub type Source = Seq<(Symbol,nat)>;

pub struct Suspended { pub frame: super::cursor::Frame, pub pending:nat }

pub enum Event { Entered(super::cursor::Cursor), Read(Symbol,super::cursor::Cursor) }

pub open spec fn event(ms:super::cursor::Macros,c:super::cursor::Cursor) -> Option<Event> {
    match super::cursor::get(ms,c) {
        Some((s,k)) if s.op==b'!' => if s.number < ms.len() {
            Some(Event::Entered(super::cursor::Cursor{stack:k.stack.push(super::cursor::Frame{body:s.number,offset:0}),..k}))
        } else {None},
        Some((s,k)) => Some(Event::Read(s,k)), None => None,
    }
}

pub proof fn event_next(ms:super::cursor::Macros,c:super::cursor::Cursor,fuel:nat)
    requires super::cursor::acyclic(ms), fuel>0
    ensures match event(ms,c) {
        Some(Event::Entered(k)) => super::cursor::next(ms,c,fuel)==super::cursor::next(ms,k,(fuel-1) as nat),
        Some(Event::Read(x,k)) => super::cursor::next(ms,c,fuel)==Some((x,k)), None => super::cursor::next(ms,c,fuel) is None,
    }
{}

pub proof fn calls_rank(ms:super::cursor::Macros, rank:Seq<u32>)
    requires rank.len()==ms.len(),
        forall|a:int,i:int| 0<=a<ms.len() && 0<=i<ms[a].len() && (#[trigger] ms[a][i]).op==b'!'
            ==> ms[a][i].number<ms.len() && rank[ms[a][i].number as int]<rank[a]
    ensures super::cursor::acyclic(ms)
{
    let witness=rank.map_values(|v:u32| v as nat);
    assert forall|a:nat,b:nat| #[trigger] super::cursor::calls(ms,a,b) implies witness[a as int]>witness[b as int] by {
        let x=Symbol{op:b'!',number:b};
        let i=choose|i:int| 0<=i<ms[a as int].len() && ms[a as int][i]==x;
        assert(ms[a as int][i].op==b'!');
    }
    assert(exists|rank:Seq<nat>| rank.len()==ms.len() &&
        forall|a:nat,b:nat| #[trigger] super::cursor::calls(ms,a,b) ==> rank[a as int]>rank[b as int]) by {
        assert(witness.len()==ms.len());
    }
}

pub proof fn resume_rest(ms:super::cursor::Macros,c:super::cursor::Cursor,line:Symbols)
    ensures super::cursor::resume(ms,super::cursor::Cursor{rest:line,..c})
            == (super::cursor::Cursor{rest:line,..super::cursor::resume(ms,c)})
    decreases c.stack.len()
{
    if c.stack.len()>0 {
        let f=c.stack.last();
        if f.body<ms.len() && f.offset>=ms[f.body as int].len() {
            resume_rest(ms,super::cursor::Cursor{stack:c.stack.drop_last(),..c},line);
        }
    }
}

pub open spec fn uncompressed(s:Source) -> Symbols {s.map_values(|x:(Symbol,nat)|x.0)}

/// Read the supplied expression using the same `next`, `leave`, and
/// `restore` operations as the compact evaluator. An operand marker returns
/// to its macro immediately after one caller expression.
pub open spec fn reads(ms:super::cursor::Macros,c:super::cursor::Cursor,
    s:Source,p:nat,ss:Seq<Suspended>,fuel:nat) -> bool
    decreases fuel
{
    if fuel==0 {false}
    else if p==0 {
        if ss.len()==0 {s.len()==0 && super::cursor::finished(ms,c)}
        else { let f=ss.last(); reads(ms,super::cursor::restore(ms,c,f.frame),s,f.pending,ss.drop_last(),(fuel-1) as nat) }
    } else {
        match super::cursor::next(ms,c,fuel) {
            Some((x,k)) if x.op==b'?' => match super::cursor::leave(k) {
                Some((f,h)) => reads(ms,h,s,1,ss.push(Suspended {frame:f,pending:(p-1) as nat}),(fuel-1) as nat),
                None => false,
            },
            Some((x,k)) => s.len()>0 && s[0].0==x && reads(ms,k,s.skip(1),(p-1+s[0].1) as nat,ss,(fuel-1) as nat),
            None => false,
        }
    }
}

proof fn reads_more(ms:super::cursor::Macros,c:super::cursor::Cursor,s:Source,p:nat,ss:Seq<Suspended>,f:nat,g:nat)
    requires f<=g,reads(ms,c,s,p,ss,f)
    ensures reads(ms,c,s,p,ss,g)
    decreases f
{
    if p==0 {
        if ss.len()>0 {
            let fr=ss.last(); reads_more(ms,super::cursor::restore(ms,c,fr.frame),s,fr.pending,ss.drop_last(),(f-1) as nat,(g-1) as nat);
        }
    } else {
        super::cursor::next_stable(ms,c,f,g);
        let (x,k)=super::cursor::next(ms,c,f)->Some_0;
        if x.op==b'?' {
            let (fr,h)=super::cursor::leave(k)->Some_0;
            reads_more(ms,h,s,1,ss.push(Suspended{frame:fr,pending:(p-1) as nat}),(f-1) as nat,(g-1) as nat);
        } else { reads_more(ms,k,s.skip(1),(p-1+s[0].1) as nat,ss,(f-1) as nat,(g-1) as nat); }
    }
}

#[verifier::opaque]
pub open spec fn same_line(ms:super::cursor::Macros,line:Symbols,source:Source) -> bool {
    if ms.len()==0 {line==uncompressed(source)}
    else {super::cursor::acyclic(ms) && exists|fuel:nat| #[trigger] reads(ms,super::cursor::start(line),source,1,seq![],fuel)}
}

pub struct Position { pub cursor:super::cursor::Cursor, pub source:Source, pub pending:nat, pub saved:Seq<Suspended> }

pub open spec fn advancing(ms:super::cursor::Macros,p:Position,q:Position) -> bool {
    if p.pending==0 {
        p.saved.len()>0 && q==Position{cursor:super::cursor::restore(ms,p.cursor,p.saved.last().frame),
            source:p.source,pending:p.saved.last().pending,saved:p.saved.drop_last()}
    } else {
        match event(ms,p.cursor) {
            Some(Event::Entered(c)) => q==(Position{cursor:c,..p}),
            Some(Event::Read(x,c)) if x.op==b'?' =>
                super::cursor::leave(c) matches Some((f,k)) && q==Position{cursor:k,source:p.source,pending:1,
                    saved:p.saved.push(Suspended{frame:f,pending:(p.pending-1) as nat})},
            Some(Event::Read(x,c)) => p.source.len()>0 && p.source[0].0==x &&
                q==Position{cursor:c,source:p.source.skip(1),pending:(p.pending-1+p.source[0].1) as nat,..p},
            _ => false,
        }
    }
}

pub open spec fn succeeds(ms:super::cursor::Macros,p:Position,f:nat) -> bool {
    reads(ms,p.cursor,p.source,p.pending,p.saved,f)
}

pub open spec fn progress(ms:super::cursor::Macros,initial:Position,p:Position,n:nat) -> bool {
    forall|f:nat| #[trigger] succeeds(ms,p,f) ==> succeeds(ms,initial,f+n)
}

pub proof fn transitive(ms:super::cursor::Macros,initial:Position,p:Position,q:Position,n:nat)
    requires super::cursor::acyclic(ms),progress(ms,initial,p,n),advancing(ms,p,q)
    ensures progress(ms,initial,q,n+1)
{
    assert forall|f:nat| #[trigger] succeeds(ms,q,f) implies succeeds(ms,initial,f+n+1) by {
        if p.pending>0 {
            event_next(ms,p.cursor,f+1);
            if let Some(Event::Entered(k))=event(ms,p.cursor) {
                let (x,h)=super::cursor::next(ms,k,f)->Some_0;
                if x.op==b'?' {
                    let (frame,c)=super::cursor::leave(h)->Some_0;
                    reads_more(ms,c,p.source,1,p.saved.push(Suspended{frame,pending:(p.pending-1) as nat}),(f-1) as nat,f);
                } else {
                    reads_more(ms,h,p.source.skip(1),(p.pending-1+p.source[0].1) as nat,p.saved,(f-1) as nat,f);
                }
            }
        }
        assert(succeeds(ms,p,f+1));
    }
}

pub proof fn get_line(ms:super::cursor::Macros,c:super::cursor::Cursor,line:Symbols)
    requires c.rest.len()==0,
        forall|i:int|0<=i<c.stack.len() ==> (#[trigger] c.stack[i]).body < ms.len()
    ensures ({
        let with=super::cursor::Cursor{rest:line,..c};
        match super::cursor::get(ms,c) {
            Some((x,k)) => super::cursor::get(ms,with)==Some((x,super::cursor::Cursor{rest:line,..k})),
            None => super::cursor::get(ms,with)==(if line.len()==0 {None}
                else {Some((line[0],super::cursor::start(line.skip(1))))}),
        }
    })
{
    resume_rest(ms,c,line);
    let k=super::cursor::resume(ms,c);
    resumed(ms,c);
    if k.stack.len()>0 {
        let f=k.stack.last();
        assert(f.body<ms.len() && f.offset<ms[f.body as int].len());
    } else { assert(k.stack =~= seq![]); }
}

pub proof fn resumed(ms:super::cursor::Macros,c:super::cursor::Cursor)
    requires forall|i:int|0<=i<c.stack.len() ==> (#[trigger] c.stack[i]).body < ms.len()
    ensures ({
        let k=super::cursor::resume(ms,c);
        k.rest==c.rest && (k.stack.len()==0 || (k.stack.last().body<ms.len() && k.stack.last().offset<ms[k.stack.last().body as int].len()))
    })
    decreases c.stack.len()
{
    if c.stack.len()>0 {
        let f=c.stack.last();
        if f.offset>=ms[f.body as int].len() {
            let ks=c.stack.drop_last();
            assert forall|i:int|0<=i<ks.len() implies (#[trigger] ks[i]).body<ms.len() by {assert(ks[i]==c.stack[i]);}
            resumed(ms,super::cursor::Cursor{stack:ks,..c});
        }
    }
}

}
