//! Terms inferred from compact syntax are well typed over the current HOL
//! declarations when the saved terms, assumptions and digits are.
use holtrace_spec::compact::{cursor,machine,terms};
use holtrace_spec::hol::*;
use holtrace_spec::trace::refine::*;
use holtrace_spec::trace::syntax::*;
use vstd::prelude::*;

verus! {

pub open spec fn sound(s:machine::State, theory:Theory)->bool {
    &&& forall|i:int| 0<=i<s.terms.len() ==> fine(theory,#[trigger] s.terms[i])
    &&& forall|i:int| 0<=i<s.scope.len() ==> fine(theory,#[trigger] s.scope[i])
    &&& match s.digits { Some((z,o,e))=>fine(theory,z)&&fine(theory,o)&&fine(theory,e),None=>true }
}

pub(crate) proof fn apply_fine(theory:Theory,s:machine::State,f:Tm,t:Tm)
    requires fine(theory,f),fine(theory,t)
    ensures machine::apply(s,f,t) matches Some((k,v)) ==> k==s && fine(theory,v)
{
    type_same(theory,f);
    type_same(theory,t);
    let ft=type_of(f);
    if is_fun(ft) {
        assert(ft->App_1 =~= seq![dom(ft),cod(ft)]);
        assert(ft==fun_ty(dom(ft),cod(ft)));
    }
}

proof fn numeral_fine(theory:Theory,s:machine::State,n:nat,bits:nat,t:Tm)
    requires sound(s,theory), fine(theory,t)
    ensures terms::numeral(s,n,bits,t) matches Some((k,v)) ==> k==s && fine(theory,v)
    decreases bits
{
    if let Some((z,o,_))=s.digits {
        if bits>0 {
            numeral_fine(theory,s,n/2,(bits-1) as nat,t);
            if let Some((k,tail))=terms::numeral(s,n/2,(bits-1) as nat,t) {
                apply_fine(theory,k,if n%2==0{z}else{o},tail);
            }
        }
    }
}

pub proof fn term_fine(theory:Theory,s:machine::State,fuel:nat)
    requires sound(s,theory)
    ensures terms::term(s,fuel) matches Some((k,v)) ==> sound(k,theory) && fine(theory,v)
    decreases fuel
{
    if fuel==0{return;}
    let f=(fuel-1) as nat;
    if let Some((k,x))=machine::read(s,fuel) {
        match x.op {
            b'%'|b'~'|b'$'=>{},
            b'@'|b'\\'=>{
                term_fine(theory,k,f);
                if let Some((k,a)) = terms::term(k,f) {
                    term_fine(theory,k,f);
                    if let Some((k,b))=terms::term(k,f) {
                        if x.op==b'@' {apply_fine(theory,k,a,b);}
                        else if let Tm::Var(n,ty)=a {abs_fine(theory,n,ty,b);}
                    }
                }
            }
            b'*'=>{
                term_fine(theory,k,f);
                if let Some((k,v))=terms::term(k,f) {
                    assert forall|i:int| 0<=i<k.terms.len()+1 implies fine(theory,#[trigger] k.terms.push(v)[i]) by {
                        if i<k.terms.len(){assert(fine(theory,k.terms[i]));}
                    }
                }
            }
            b'X'=>{if let Some((_,_,e))=k.digits{numeral_fine(theory,k,x.number,terms::bit_length(x.number),e);}}
            b'Y'=>{
                term_fine(theory,k,f);
                if let Some((k,t))=terms::term(k,f){numeral_fine(theory,k,x.number,30,t);}
            }
            b'?'=>{
                if let Some((_,c))=cursor::leave(k.input) {
                    term_fine(theory,machine::State{input:c,..k},f);
                }
            }
            _=>{}
        }
    }
}

}
