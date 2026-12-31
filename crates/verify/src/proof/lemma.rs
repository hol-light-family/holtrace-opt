//! From the individual checks of a compact lemma application to its file semantics.
use holtrace_spec::compact::{derived, lemma as model, machine};
use holtrace_spec::trace::syntax::*;
use vstd::prelude::*;

verus! {
// These are the checks made before reading the operands of a lemma application.
pub(crate) proof fn refused_header(s: machine::State, op: u8, n: nat, h: nat,
    g: holtrace_spec::compact::goals::Goal, enter: bool)
    requires ({
        let th = machine::kernel(s).ths[h as int];
        let hs = if model::with_hyps(op) { th.hyps } else { seq![] };
        let eq = model::with_equation(op);
        let offset = hs.len() + (if eq { 1nat } else { 0nat });
        let st = model::strip(s, th.c, model::premises(hs), (n-offset) as nat, eq);
        h >= machine::kernel(s).ths.len() || n < offset || st is None ||
            (model::parts(st->Some_0.0, g) matches Some((p,t)) &&
                model::capture(nameless(p), model::Subject {term:t, form:false},
                    Set::empty(), Map::empty()) is None)
    }),
    ensures forall|f:nat, from:holtrace_spec::compact::eval::RunFrom|
        #[trigger] model::use_lemma(s, op, n, h, g, enter, from, f) is None,
{
    hide(machine::kernel); hide(model::strip); hide(model::parts); hide(model::capture);
    hide(model::explicit); hide(model::read_premises); hide(model::open_antecedents);
    hide(derived::inst); hide(model::discharge);
}

pub(crate) proof fn result(s:machine::State,op:u8,n:nat,h:nat,g:holtrace_spec::compact::goals::Goal,enter:bool,
    from:holtrace_spec::compact::eval::RunFrom,f:nat,ants:nat,first:bool,eq:bool,v:Seq<Tm>,initial:model::Values,
    entered:machine::State,ps:Seq<model::Pending>,s1:machine::State,v1:model::Values,s2:machine::State,v2:model::Values,
    done:Map<nat,Option<nat>>,last:machine::State,vals:model::Values,end:machine::State,out:nat)
    requires h<machine::kernel(s).ths.len(),first==model::terms_first(op),eq==model::with_equation(op),
        ({
            let th=machine::kernel(s).ths[h as int];let hs=if model::with_hyps(op){th.hyps}else{seq![]};
            let st=model::strip(s,th.c,model::premises(hs),ants,eq);let pat=st->Some_0.0;
            &&& hs.len()+(if eq{1nat}else{0nat})+ants==n && st is Some && ps==st->Some_0.1
            &&& entered==(if enter{model::entry(s,op,n,h,pat,g)}else{s})
            &&& (match model::parts(pat,g) {Some((t,u))=>model::capture(nameless(t),model::Subject{term:u,form:false},Set::empty(),Map::empty()),None=>Some(Map::empty())})==Some(initial)
            &&& v==model::variables_of(th.hyps,model::variables(nameless(th.c),seq![]))
        }),
        (if first{model::explicit(entered,v,initial,f)}else{Some((entered,initial))})==Some((s1,v1)),
        model::read_premises(s1,ps,v1,Map::empty(),from,f)==Some((s2,(v2,done))),model::explicit(s2,v,v2,f)==Some((last,vals)),
        ({
            let opened=model::open_antecedents(last,h,ants);let sub=derived::inst(opened->Some_0.0,opened->Some_0.1,model::pairs(v,vals));
            &&& opened is Some && sub is Some && model::discharge(sub->Some_0.0,sub->Some_0.1,done,0,n,eq)==Some((end,out))
        })
    ensures model::use_lemma(s,op,n,h,g,enter,from,f)==Some((end,out))
{
    hide(model::explicit);hide(model::read_premises);hide(model::open_antecedents);hide(model::discharge);
    hide(derived::inst);hide(machine::records);hide(machine::kernel);hide(model::strip);hide(model::capture);
}

pub(crate) proof fn refused(s:machine::State,op:u8,n:nat,h:nat,g:holtrace_spec::compact::goals::Goal,enter:bool,
    from:holtrace_spec::compact::eval::RunFrom,f:nat,ants:nat,first:bool,eq:bool,v:Seq<Tm>,initial:model::Values,
    entered:machine::State,ps:Seq<model::Pending>,s1:machine::State,v1:model::Values,s2:machine::State,v2:model::Values,
    done:Map<nat,Option<nat>>,last:machine::State,vals:model::Values,at:nat)
    requires h<machine::kernel(s).ths.len(),first==model::terms_first(op),eq==model::with_equation(op),
        ({
            let th=machine::kernel(s).ths[h as int];let hs=if model::with_hyps(op){th.hyps}else{seq![]};
            let st=model::strip(s,th.c,model::premises(hs),ants,eq);let pat=st->Some_0.0;
            &&& hs.len()+(if eq{1nat}else{0nat})+ants==n && st is Some && ps==st->Some_0.1
            &&& entered==(if enter{model::entry(s,op,n,h,pat,g)}else{s})
            &&& (match model::parts(pat,g) {Some((t,u))=>model::capture(nameless(t),model::Subject{term:u,form:false},Set::empty(),Map::empty()),None=>Some(Map::empty())})==Some(initial)
            &&& v==model::variables_of(th.hyps,model::variables(nameless(th.c),seq![]))
        }),
        at<4,
        (if first{model::explicit(entered,v,initial,f)}else{Some((entered,initial))})==(if at==0{None}else{Some((s1,v1))}),
        at>0 ==> model::read_premises(s1,ps,v1,Map::empty(),from,f)==(if at==1{None}else{Some((s2,(v2,done)))}),
        at>1 ==> model::explicit(s2,v,v2,f)==(if at==2{None}else{Some((last,vals))}),
        at==3 ==> ({
            let opened=model::open_antecedents(last,h,ants);let sub=derived::inst(opened->Some_0.0,opened->Some_0.1,model::pairs(v,vals));
            opened is None || sub is None || model::discharge(sub->Some_0.0,sub->Some_0.1,done,0,n,eq) is None
        })
    ensures model::use_lemma(s,op,n,h,g,enter,from,f) is None
{
    hide(model::explicit);hide(model::read_premises);hide(model::open_antecedents);hide(model::discharge);
    hide(derived::inst);hide(machine::records);hide(machine::kernel);hide(model::strip);hide(model::capture);
}
}
