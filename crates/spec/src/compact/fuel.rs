//! Independence of fuel. The evaluation functions take a bound on the recursion
//! depth, because Verus needs definitions that terminate. A larger bound gives the
//! same result, so the bytes of a file determine what it proves.
use super::{cursor, eval::*, file, goals::Goal, lemma, machine::*, terms, wire::*};
use crate::trace::syntax::*;
use vstd::prelude::*;

verus! {

/// Evaluation may finish for the first time with a larger fuel bound.
spec fn preserves<A>(small: Option<A>, large: Option<A>) -> bool {
    small is Some ==> large == small
}

proof fn read(s: State, f: nat, more: nat)
    requires f <= more
    ensures preserves(super::machine::read(s, f), super::machine::read(s, more))
{
    if cursor::next(s.macros, s.input, f) is Some {
        cursor::next_stable(s.macros, s.input, f, more);
    }
}

proof fn operands(s: State, f: nat, more: nat)
    requires f <= more
    ensures preserves(terms::term(s, f), terms::term(s, more)),
        preserves(terms::ty(s, f), terms::ty(s, more)),
        preserves(terms::hyp_number(s, f), terms::hyp_number(s, more))
    decreases f
{
    hide(terms::numeral);
    if f == 0 { return; }
    read(s, f, more);
    let (k, x) = match super::machine::read(s, f) { Some(v) => v, None => return };
    assert(super::machine::read(s, more) == Some((k, x)));
    let a = (f - 1) as nat;
    let b = (more - 1) as nat;
    if x.op == b'?' {
        if let Some((_, input)) = cursor::leave(k.input) {
            let child = State { input, ..k };
            operands(child, a, b);
        }
    } else if x.op == b'@' || x.op == b'\\' || x.op == b'*' || x.op == b'Y' {
        operands(k, a, b);
        if let Some((second, _)) = terms::term(k, a) {
            if x.op == b'@' || x.op == b'\\' { operands(second, a, b); }
        }
    }
}

proof fn pairs<A>(s: State, n: nat, a: spec_fn(State)->Out<A>, b: spec_fn(State)->Out<A>)
    requires forall|k: State| preserves(#[trigger] a(k), b(k))
    ensures preserves(terms::pairs(s, n, a), terms::pairs(s, n, b))
    decreases n
{
    if n > 0 {
        if let Some((k, _)) = a(s) {
            if let Some((end, _)) = a(k) { pairs(end, (n - 1) as nat, a, b); }
        }
    }
}

spec fn extends_run(a: Run, b: Run) -> bool {
    forall|k: State, g: Goal| preserves(#[trigger] a(k, g), b(k, g))
}
spec fn extends_from(a: RunFrom, b: RunFrom) -> bool {
    forall|k: State, x: Symbol, g: Goal| preserves(#[trigger] a(k, x, g), b(k, x, g))
}

proof fn mp_all(s: State, h: nat, n: nat, a: Run, b: Run)
    requires extends_run(a, b)
    ensures preserves(super::eval::mp_all(s, h, n, a), super::eval::mp_all(s, h, n, b))
    decreases n
{
    hide(super::derived::mp);
    if n == 0 { return; }
    if let Some((k, (p, _))) = super::derived::split_imp(s,concl(s,h)) {
        if let Some((k1,x)) = a(k,Goal::Whole(p)) {
            assert(b(k,Goal::Whole(p)) == Some((k1,x)));
            if let Some((k2,t)) = super::derived::mp(k1,h,x) { mp_all(k2,t,(n-1) as nat,a,b); }
        }
    }
}

proof fn ordinary(s: State, x: Symbol, g: Goal, a: Run, b: Run, f: nat, more: nat)
    requires f <= more, extends_run(a, b)
    ensures preserves(super::eval::ordinary(s, x, g, a, f), super::eval::ordinary(s, x, g, b, more))
{
    hide(super::derived::mp); hide(super::derived::conv); hide(super::derived::beta);
    hide(super::derived::ordered_inst); hide(super::derived::inst); hide(super::derived::inst_type); hide(super::derived::cut);
    hide(super::machine::infer); hide(terms::term); hide(terms::ty); hide(terms::hyp_number);
    assert forall|k:State| preserves(#[trigger] terms::term(k, f), terms::term(k, more)) by { operands(k, f, more); }
    match x.op {
        b's' | b'o' => {
            let small = |k: State| terms::term(k, f);
            let large = |k: State| terms::term(k, more);
            assert forall|k:State| preserves(#[trigger] terms::pairs(k, x.number, small), terms::pairs(k, x.number, large))
                by { pairs(k, x.number, small, large); }
        },
        b't' => {
            let small = |k: State| terms::ty(k, f);
            let large = |k: State| terms::ty(k, more);
            assert forall|k:State| preserves(#[trigger] terms::ty(k, f), terms::ty(k, more)) by { operands(k, f, more); }
            assert forall|k:State| preserves(#[trigger] terms::pairs(k, x.number, small), terms::pairs(k, x.number, large))
                by { pairs(k, x.number, small, large); }
        },
        b'g' => {
            assert forall|k:State| preserves(#[trigger] terms::hyp_number(k, f), terms::hyp_number(k, more))
                by { operands(k, f, more); }
        },
        b'a' => {
            if let Some((k,h)) = a(s, Goal::Any) { mp_all(k, h, x.number, a, b); }
        },
        b'x' => { match g { Goal::Right(_) => {}, Goal::Whole(_) => {}, _ => {} } },
        b'z' | b'h' | b'm' | b'n' | b'y' => {},
        b'v' | b'w' | b'p' | b'q' => { match g { Goal::Right(_) => {}, Goal::Whole(_) => {}, _ => {} } },
        b'b' | b'r' | b'u' | b'e' | b'f' | b'_' => {},
        _ => {},
    }
}

proof fn bindings(s: State, vars: Seq<Tm>, vs: lemma::Values, f: nat, more: nat)
    requires f <= more
    ensures preserves(lemma::explicit(s, vars, vs, f), lemma::explicit(s, vars, vs, more))
    decreases vars.len()
{
    hide(terms::term);
    if vars.len() != 0 {
        let v = vars[0];
        if vs.contains_key(v) { bindings(s, vars.skip(1), vs, f, more); }
        else if let Some((k,t)) = terms::term(s, f) {
            operands(s, f, more);
            if type_of(t) == type_of(v) { bindings(k, vars.skip(1), vs.insert(v,t), f, more); }
        }
    }
}

proof fn premise(s: State, g: Goal, hyp: bool, a: RunFrom, b: RunFrom, f: nat, more: nat)
    requires extends_from(a, b), f <= more
    ensures preserves(lemma::premise(s, g, hyp, a, f), lemma::premise(s, g, hyp, b, more))
    decreases f
{
    read(s, f, more);
    if f > 0 {
        if let Some((k,x)) = super::machine::read(s,f) {
            operands(k, f, more);
            if x.op == b'?' {
                if let Some((_,input)) = cursor::leave(k.input) {
                    premise(State { input, ..k }, g, hyp, a, b, (f-1) as nat, (more-1) as nat);
                }
            }
        }
    }
}

proof fn premises(s: State, ps: Seq<lemma::Pending>, vs: lemma::Values, done: Map<nat,Option<nat>>,
    a: RunFrom, b: RunFrom, f: nat, more: nat)
    requires extends_from(a, b), f <= more
    ensures preserves(lemma::read_premises(s,ps,vs,done,a,f), lemma::read_premises(s,ps,vs,done,b,more))
    decreases ps.len()
{
    hide(lemma::capture); hide(lemma::next_premise); hide(lemma::premise_goal); hide(lemma::premise);
    if ps.len() > 0 {
        let i = lemma::next_premise(ps,vs,0);
        if i < ps.len() {
            let p = ps[i as int];
            let goal = lemma::premise_goal(p,vs);
            premise(s, goal, p.hypothesis, a, b, f, more);
            if let Some((k, (subject, hit))) = lemma::premise(s,goal,p.hypothesis,a,f) {
                if let Some(w) = lemma::capture(nameless(p.term),subject,Set::empty(),vs) {
                    premises(k, ps.remove(i as int), w, done.insert(p.index,hit), a, b, f, more);
                }
            }
        }
    }
}

proof fn use_lemma(s: State, op: u8, n: nat, h: nat, g: Goal, enter: bool, a: RunFrom, b: RunFrom, f: nat, more: nat)
    requires extends_from(a,b), f <= more
    ensures preserves(lemma::use_lemma(s,op,n,h,g,enter,a,f), lemma::use_lemma(s,op,n,h,g,enter,b,more))
{
    hide(lemma::strip); hide(lemma::capture); hide(lemma::explicit); hide(lemma::read_premises);
    hide(lemma::entry); hide(lemma::discharge); hide(lemma::open_antecedents); hide(super::derived::ordered_inst); hide(super::derived::inst);
    assert forall|k: State, vars: Seq<Tm>, vs: lemma::Values|
        preserves(#[trigger] lemma::explicit(k,vars,vs,f), lemma::explicit(k,vars,vs,more)) by {
        bindings(k,vars,vs,f,more);
    }
    assert forall|k: State, ps: Seq<lemma::Pending>, vs: lemma::Values, done: Map<nat,Option<nat>>|
        preserves(#[trigger] lemma::read_premises(k,ps,vs,done,a,f), lemma::read_premises(k,ps,vs,done,b,more)) by {
        premises(k,ps,vs,done,a,b,f,more);
    }
}

proof fn read_lemma(s: State, a: RunFrom, b: RunFrom, f: nat, more: nat)
    requires extends_from(a, b), f <= more
    ensures preserves(lemma::read_lemma(s,a,f), lemma::read_lemma(s,b,more))
    decreases f
{
    read(s,f,more);
    if f > 0 {
        if let Some((k,x)) = super::machine::read(s,f) {
            if x.op == b'?' {
                if let Some((_,input)) = cursor::leave(k.input) {
                    read_lemma(State { input, ..k },a,b,(f-1) as nat,(more-1) as nat);
                }
            }
        }
    }
}

spec fn use_rule() -> UseRule {
    |s:State, op:u8, n:nat, g:Goal, e:bool, r:Run, z:RunFrom, f:nat| lemma::family(s,op,n,g,e,r,z,f)
}
spec fn find_rule() -> FindRule {
    |s:State, g:Goal, r:Run, z:RunFrom, f:nat| lemma::find(s,g,r,z,f)
}
spec fn run(f: nat) -> Run {
    |s:State, g:Goal| super::eval::expression(s,g,use_rule(),find_rule(),f)
}
spec fn from(f: nat) -> RunFrom {
    |s:State, x:Symbol, g:Goal| super::eval::from_symbol(s,x,g,use_rule(),find_rule(),f)
}

proof fn family(s: State, op: u8, n: nat, g: Goal, enter: bool, a: Run, b: Run, c: RunFrom, d: RunFrom, f: nat, more: nat)
    requires extends_from(c,d), f <= more
    ensures preserves(lemma::family(s,op,n,g,enter,a,c,f), lemma::family(s,op,n,g,enter,b,d,more))
{
    hide(lemma::use_lemma); hide(lemma::read_lemma);
    read_lemma(s,c,d,f,more);
    if let Some((k,h)) = lemma::read_lemma(s,c,f) { use_lemma(k,op,n,h,g,enter,c,d,f,more); }
}

proof fn enter(s: State, g: Goal, a: Run, b: Run, c: RunFrom, d: RunFrom, f: nat, more: nat)
    requires extends_from(c,d), f <= more
    ensures preserves(super::eval::enter(s,g,a,c,use_rule(),f), super::eval::enter(s,g,b,d,use_rule(),more))
    decreases f
{
    hide(lemma::family);
    if f == 0 { return; }
    read(s,f,more);
    if let Some((k,x)) = super::machine::read(s,f) {
        if x.op == b'?' {
            if let Some((_,input)) = cursor::leave(k.input) {
                enter(State { input, ..k },g,a,b,c,d,(f-1) as nat,(more-1) as nat);
            }
        } else if family_op(x.op) { family(k,x.op,x.number,g,true,a,b,c,d,f,more); }
    }
}

/// Unfold one level, keeping the recursive callbacks as explicit functions.
proof fn unfold(s: State, x: Symbol, g: Goal, f: nat)
    requires f > 0
    ensures from(f)(s,x,g) == dispatch(s,x,g,use_rule(),find_rule(),run((f-1) as nat),from((f-1) as nat),f)
{
    hide(dispatch);
    let a=run((f-1) as nat);
    let c=from((f-1) as nat);
    let v=dispatch(s,x,g,use_rule(),find_rule(),a,c,f);
    assert forall|b:Run, d:RunFrom| #[trigger] dispatch(s,x,g,use_rule(),find_rule(),b,d,f)!=v implies
        (exists|k:State,q:Goal| #[trigger] b(k,q)!=a(k,q)) ||
        (exists|k:State,y:Symbol,q:Goal| #[trigger] d(k,y,q)!=c(k,y,q)) by {
        if !(exists|k:State,q:Goal| #[trigger] b(k,q)!=a(k,q)) { assert(a =~= b); }
        if !(exists|k:State,y:Symbol,q:Goal| #[trigger] d(k,y,q)!=c(k,y,q)) { assert(c =~= d); }
    }
    reveal_with_fuel(super::eval::expression,4);
    reveal_with_fuel(super::eval::from_symbol,4);
}

proof fn expressions(f: nat, more: nat)
    requires f <= more
    ensures extends_run(run(f), run(more)), extends_from(from(f), from(more))
    decreases f
{
    hide(super::eval::ordinary); hide(super::eval::enter); hide(lemma::family); hide(lemma::use_lemma);
    hide(lemma::net::select);
    if f > 0 { expressions((f-1) as nat,(more-1) as nat); }
    assert forall|s:State, x:Symbol, g:Goal| preserves(#[trigger] from(f)(s,x,g),from(more)(s,x,g)) by {
        if f > 0 {
            let a=run((f-1) as nat); let b=run((more-1) as nat);
            let c=from((f-1) as nat); let d=from((more-1) as nat);
            let goal=super::goals::exact(g);
            if x.op == b'?' {
                if let Some((_,input))=cursor::leave(s.input) {
                    assert(preserves(a(State{input,..s},g),b(State{input,..s},g)));
                }
            } else if x.op == b'*' {
                assert(preserves(a(s,g),b(s,g)));
            } else if x.op == b'.' {
            } else if family_op(x.op) { family(s,x.op,x.number,goal,false,a,b,c,d,f,more); }
            else if x.op==b';' { enter(s,goal,a,b,c,d,f,more); }
            else if x.op==b',' {
                if let Some((side,t,_))=super::goals::key(super::goals::exact(goal)) {
                    if let Some(e)=lemma::net::select(s.rules,side,t) {
                        use_lemma(s,e.op,e.count,e.lemma,goal,false,c,d,f,more);
                    }
                }
            } else { ordinary(s,x,goal,a,b,f,more); }
            unfold(s,x,g,f);
            unfold(s,x,g,more);
            assert(preserves(super::eval::from_symbol(s,x,g,use_rule(),find_rule(),f),
                super::eval::from_symbol(s,x,g,use_rule(),find_rule(),more)));
        }
    }
    assert forall|s:State, g:Goal| preserves(#[trigger] run(f)(s,g),run(more)(s,g)) by {
        read(s,f,more);
        if let Some((k,x)) = super::machine::read(s,f) {
            assert(preserves(from(f)(k,x,g),from(more)(k,x,g)));
        }
    }
}

proof fn commands(xs: Seq<Command>, size: nat, f: nat, more: nat)
    requires f <= more
    ensures preserves(file::commands(xs,size,use_rule(),find_rule(),f), file::commands(xs,size,use_rule(),find_rule(),more))
    decreases xs.len()
{
    hide(super::eval::expression); hide(terms::term);
    if xs.len() > 0 {
        commands(xs.drop_last(),size,f,more);
        if let Some(s)=file::commands(xs.drop_last(),size,use_rule(),find_rule(),f) {
            expressions(f,more);
            assert forall|k:State| preserves(#[trigger] terms::term(k,f),terms::term(k,more)) by { operands(k,f,more); }
            match xs.last() {
                Command::Proof(xs) => {
                    let k = State {input:cursor::start(xs),..s};
                    assert(preserves(run(f)(k,Goal::Any),run(more)(k,Goal::Any)));
                },
                Command::Term(_) | Command::Digits(_) => {},
                _ => {},
            }
        }
    }
}

/// Any fuel sufficient for the file gives the same final state at larger bounds.
pub proof fn evaluate_stable(file: File, fuel: nat, more: nat)
    requires fuel <= more, file::evaluate(file, fuel) is Some
    ensures file::evaluate(file, more) == file::evaluate(file, fuel)
{
    commands(file.commands,file.recent,fuel,more);
}

/// At a fixed fuel bound a successful file has evaluated every prefix.
pub proof fn evaluated_prefix(p: File, f: File, fuel: nat)
    requires p.recent == f.recent, p.commands.is_prefix_of(f.commands),
        file::evaluate(f,fuel) is Some
    ensures file::evaluate(p,fuel) is Some
    decreases f.commands.len()-p.commands.len()
{
    hide(file::line);
    if p.commands.len() == f.commands.len() {
        assert(p.commands =~= f.commands);
    } else {
        let prev = File { commands: f.commands.drop_last(), ..f };
        assert(p.commands.is_prefix_of(prev.commands));
        assert(file::evaluate(prev,fuel) is Some) by { reveal_with_fuel(file::commands,1); }
        evaluated_prefix(p,prev,fuel);
    }
}

/// The bytes determine the entire replay state, including all declarations.
pub proof fn unique(bytes: Seq<u8>, a: crate::trace::state::St, b: crate::trace::state::St)
    requires file::validates(bytes,a), file::validates(bytes,b)
    ensures a == b
{
    let (p,x) = choose|f:File,n:nat| #[trigger] parses(bytes,f) &&
        (#[trigger] file::evaluate(f,n) matches Some(s) && kernel(s)==a);
    let (q,y) = choose|f:File,n:nat| #[trigger] parses(bytes,f) &&
        (#[trigger] file::evaluate(f,n) matches Some(s) && kernel(s)==b);
    parse_unique(bytes,p,q);
    if x <= y { evaluate_stable(p,x,y); } else { evaluate_stable(p,y,x); }
}

}
