use crate::kernel::arena::*;
use holtrace_spec::{presentation,trace::syntax::*};
use std::collections::HashSet;
use vstd::prelude::*;


verus! {

broadcast use {vstd::std_specs::hash::group_hash_axioms,vstd::std_specs::borrow::group_borrow_axioms};

spec fn known(a:&Arena, seen:Set<u32>)->ISet<Name> {
    ISet::new(|n:Name|exists|i:u32|#[trigger] seen.contains(i) && i<a.tv@.len() && a.tv@[i as int]==Ty::Var(n))
}

spec fn complete(a:&Arena, seen:Set<u32>)->bool {
    forall|i:u32,n:Name| #[trigger] seen.contains(i) && i<a.tv@.len() &&
        #[trigger] ty_has_var(n,a.tv@[i as int]) ==> known(a,seen).contains(n)
}

spec fn prefix_vars(xs:Seq<Ty>,n:Name)->bool {
    exists|j:int| 0<=j<xs.len() && ty_has_var(n,#[trigger] xs[j])
}

#[verifier::spinoff_prover]
fn visit(a:&Arena,y:u32,seen:&mut HashSet<u32>)->()
    requires a.wf(),y<a.tv@.len(),vstd::std_specs::hash::hash_set_inv(old(seen)), complete(a,old(seen)@)
    ensures vstd::std_specs::hash::hash_set_inv(final(seen)),complete(a,final(seen)@),final(seen)@.contains(y),
        forall|n:Name| #[trigger] known(a,final(seen)@).contains(n) ==
            (known(a,old(seen)@).contains(n) || ty_has_var(n,a.tv@[y as int])),
        old(seen)@.subset_of(final(seen)@)
    decreases y
{
    let ghost start=known(a,seen@); let ghost ty=a.tv@[y as int];
    if seen.contains(&y) {return;}
    proof {reveal(Arena::wf_tys);assert(ty_ok(a.nv@,a.tv@,a.tys@[y as int],y as int));}

    match &a.tys[y as usize] {
        TyNode::Var(_)=>{},
        TyNode::App(_,xs)=>{
            let ghost args=ty->App_1;
            for i in 0..xs.len()
                invariant a.wf(),y<a.tv@.len(),vstd::std_specs::hash::hash_set_inv(seen),complete(a,seen@),start==known(a,old(seen)@),
                    args==xs@.map_values(|k:u32|a.tv@[k as int]),ty==a.tv@[y as int],ty is App,
                    forall|j:int|0<=j<xs.len() ==> (#[trigger] xs@[j])<y,
                    forall|n:Name| #[trigger] known(a,seen@).contains(n) ==
                        (start.contains(n) || prefix_vars(args.take(i as int),n)),
                    old(seen)@.subset_of(seen@)
            {
                let ghost was=known(a,seen@); let ghost part=args.take(i as int);
                let child=xs[i];
                visit(a,child,seen);
                proof {
                    assert(args[i as int]==a.tv@[child as int]);
                    assert forall|n:Name| #[trigger] prefix_vars(args.take(i+1int),n)
                        == (prefix_vars(part,n)||ty_has_var(n,args[i as int])) by {
                        if prefix_vars(args.take(i+1int),n) {
                            let j=choose|j:int|0<=j<i+1 && ty_has_var(n,#[trigger] args.take(i+1int)[j]);
                            if j<i {assert(part[j]==args[j]);}
                        } else if prefix_vars(part,n) {
                            let j=choose|j:int|0<=j<i && ty_has_var(n,#[trigger] part[j]);
                            assert(args.take(i+1int)[j]==part[j]);
                        }else {assert(args.take(i+1int)[i as int]==args[i as int]);}
                    }
                }
            }
            assert(args.take(xs.len() as int) =~= args);
            assert forall|n:Name| #[trigger] ty_has_var(n,ty)==prefix_vars(args,n) by {};

        }
    }
    let ghost before=seen@;
    seen.insert(y);
    assert forall|n:Name| #[trigger] known(a,seen@).contains(n) == (known(a,before).contains(n)||ty==Ty::Var(n)) by {
        if known(a,seen@).contains(n) {
            let k=choose|k:u32|#[trigger] seen@.contains(k) && k<a.tv@.len() && a.tv@[k as int]==Ty::Var(n);
            if k!=y {assert(before.contains(k));}
        } else if known(a,before).contains(n) {
            let k=choose|k:u32|#[trigger] before.contains(k) && k<a.tv@.len() && a.tv@[k as int]==Ty::Var(n);
            assert(seen@.contains(k));
        } else if ty==Ty::Var(n) { assert(seen@.contains(y)); }
    }
    assert forall|i:u32,n:Name| #[trigger] seen@.contains(i) && i<a.tv@.len() && #[trigger] ty_has_var(n,a.tv@[i as int])
        implies known(a,seen@).contains(n) by {
        if i!=y {assert(before.contains(i));} else {match ty { _=>{} }}
    }
}

#[verifier::spinoff_prover]
fn has_all(a:&Arena,y:u32,known_ids:&HashSet<u32>,good:&mut HashSet<u32>)->(r:bool)
    requires a.wf(),y<a.tv@.len(),vstd::std_specs::hash::hash_set_inv(known_ids),vstd::std_specs::hash::hash_set_inv(old(good)),
        forall|k:u32,n:Name| #[trigger] old(good)@.contains(k) && k<a.tv@.len() && #[trigger] ty_has_var(n,a.tv@[k as int])
            ==> known(a,known_ids@).contains(n)
    ensures vstd::std_specs::hash::hash_set_inv(final(good)),old(good)@.subset_of(final(good)@),
        forall|k:u32,n:Name| #[trigger] final(good)@.contains(k) && k<a.tv@.len() && #[trigger] ty_has_var(n,a.tv@[k as int])
            ==> known(a,known_ids@).contains(n),
        r==(forall|n:Name| #[trigger] ty_has_var(n,a.tv@[y as int]) ==> known(a,known_ids@).contains(n))
    decreases y
{
    if good.contains(&y) {return true;}
    let ghost ty=a.tv@[y as int];let ghost names=known(a,known_ids@);
    proof {reveal(Arena::wf_tys);assert(ty_ok(a.nv@,a.tv@,a.tys@[y as int],y as int));}
    match &a.tys[y as usize] {
        TyNode::Var(n)=>{
            if !known_ids.contains(&y) {
                proof {if names.contains(a.nv@[*n as int]) {
                    let k=choose|k:u32|#[trigger] known_ids@.contains(k) && k<a.tv@.len() && a.tv@[k as int]==ty;
                    a.inj_ty(k as int,y as int);
                } assert(ty_has_var(a.nv@[*n as int],ty));}
                return false;
            }
            assert(names.contains(a.nv@[*n as int]));
        },
        TyNode::App(_,xs)=>{
            let ghost args=ty->App_1;
            for i in 0..xs.len()
                invariant vstd::std_specs::hash::hash_set_inv(known_ids),vstd::std_specs::hash::hash_set_inv(good),a.wf(),y<a.tv@.len(),args==ty->App_1,ty==a.tv@[y as int],ty is App,names==known(a,known_ids@),
                    old(good)@.subset_of(good@),args==xs@.map_values(|k:u32|a.tv@[k as int]),
                    forall|k:u32,n:Name| #[trigger] good@.contains(k) && k<a.tv@.len() && #[trigger] ty_has_var(n,a.tv@[k as int]) ==> names.contains(n),
                    forall|j:int|0<=j<xs.len() ==> (#[trigger] xs@[j])<y,
                    forall|j:int,n:Name|0<=j<i && #[trigger] ty_has_var(n,args[j]) ==> names.contains(n)
            {
                let id=xs[i];
                assert(xs@[i as int]<y);
                assert(args[i as int]==a.tv@[id as int]);
                if !has_all(a,id,known_ids,good) {
                    proof {let n=choose|n:Name| #[trigger] ty_has_var(n,args[i as int])&&!names.contains(n);
                        assert(ty_has_var(n,ty));}
                    return false;
                }
            }
            assert forall|n:Name| #[trigger] ty_has_var(n,ty) implies names.contains(n) by {
                let j=choose|j:int|0<=j<args.len() && ty_has_var(n,#[trigger] args[j]);
                assert(names.contains(n));
            }
        }
    }
    good.insert(y);
    true
}

fn walk(a:&Arena,y:u32,args:u64,seen:&mut HashSet<u32>)->(r:bool)
    requires a.wf(),y<a.tv@.len(),vstd::std_specs::hash::hash_set_inv(old(seen)),complete(a,old(seen)@)
    ensures r==presentation::fixed(a.tv@[y as int],args as nat,known(a,old(seen)@))
    decreases args
{
    let ghost original=known(a,seen@);
    if args>0 {
        if let Some((d,c))=a.dest_fun(y) {
            visit(a,d,seen);
            assert(known(a,seen@) =~= ISet::new(|n:Name|original.contains(n)||ty_has_var(n,dom(a.tv@[y as int]))));
            return walk(a,c,args-1,seen);
        }
    }
    has_all(a,y,seen,&mut HashSet::new())

}

pub(super) fn fixed(a:&Arena,y:u32,args:u64)->(r:bool)
    requires a.wf(),y<a.tv@.len()
    ensures r==presentation::exposed(a.tv@[y as int],args as nat)
{
    let mut seen=HashSet::<u32>::new();
    assert(known(a,seen@) =~= ISet::empty());
    walk(a,y,args,&mut seen)
}
}
