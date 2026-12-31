use crate::kernel::arena::*;
use crate::kernel::subst::clone_bytes;
use holtrace_spec::trace::syntax::*;
use vstd::prelude::*;
verus! {

pub(super) open spec fn mapped<T>(ids: Seq<u32>, target: Seq<T>, source: Seq<T>) -> bool {
    &&& ids.len() <= source.len()
    &&& forall|i: int| 0 <= i < ids.len() ==> (#[trigger] ids[i]) < target.len()
        && target[ids[i] as int] == source[i]
}

proof fn append<T>(ids: Seq<u32>, id: u32, before: Seq<T>, after: Seq<T>, source: Seq<T>)
    requires mapped(ids, before, source), ids.len() < source.len(),
        before.is_prefix_of(after), id < after.len(), after[id as int] == source[ids.len() as int]
    ensures mapped(ids.push(id), after, source)
{
    assert forall|i: int| 0 <= i < ids.push(id).len() implies
        (#[trigger] ids.push(id)[i]) < after.len() && after[ids.push(id)[i] as int] == source[i]
        by { if i < ids.len() { assert(ids[i] < before.len()); } }
}

pub(super) struct Import { pub names: Vec<u32>, pub types: Vec<u32>, pub terms: Vec<u32> }
impl Import {
    pub(super) open spec fn represents(&self, a: &Arena, b: &Arena) -> bool {
        &&& self.names.len() == b.nv@.len() && mapped(self.names@, a.nv@, b.nv@)
        &&& self.types.len() == b.tv@.len() && mapped(self.types@, a.tv@, b.tv@)
        &&& self.terms.len() == b.mv@.len() && mapped(self.terms@, a.mv@, b.mv@)
    }
}

fn names(a: &mut Arena, b: &Arena) -> (r: Option<Vec<u32>>)
    requires old(a).wire@ ==> b.wire@, old(a).wf(), b.wf()
    ensures final(a).wf(), final(a).ext(old(a)), r is None ==> final(a).full(),
        r matches Some(v) ==> v.len() == b.nv@.len() && mapped(v@, final(a).nv@, b.nv@)
{
    proof { reveal(Arena::wf_names); }
    let mut ids = Vec::new();
    while ids.len() < b.names.len()
        invariant old(a).wire@ ==> b.wire@, b.wf(), b.names.len() == b.nv@.len(), a.wf(), a.ext(old(a)),
            mapped(ids@, a.nv@, b.nv@),
            forall|j: int| 0 <= j < b.nv@.len() ==> #[trigger] b.names@[j]@ == b.nv@[j]
        decreases b.names.len() - ids.len()
    {
        let ghost (prev, old_ids) = (*a, ids@);
        proof {reveal(Arena::wf_names);if a.wire@ {assert(holtrace_spec::spelling::printable_name(b.nv@[ids.len() as int]));}}
        let id = a.name(clone_bytes(&b.names[ids.len()]));
        proof { a.ext_trans(&prev, old(a)); }
        let id = match id { Some(id) => id, None => return None };
        ids.push(id);
        proof {
            assert(prev.nv@.is_prefix_of(a.nv@));
            append(old_ids, id, prev.nv@, a.nv@, b.nv@);
        }
    }
    Some(ids)
}

fn type_node(a: &Arena, b: &Arena, i: usize, ns: &Vec<u32>, ys: &Vec<u32>) -> (r: TyNode)
    requires a.wf(), b.wf(), i < b.tv@.len(), i == ys.len(),
        mapped(ns@, a.nv@, b.nv@), ns.len() == b.nv@.len(), mapped(ys@, a.tv@, b.tv@)
    ensures ty_ok(a.nv@, a.tv@, r, a.tv@.len() as int), ty_val(a.nv@, a.tv@, r) == b.tv@[i as int]
{
    proof { reveal(Arena::wf_tys); assert(ty_ok(b.nv@, b.tv@, b.tys@[i as int], i as int)); }
    match &b.tys[i] {
        TyNode::Var(n) => TyNode::Var(ns[*n as usize]),
        TyNode::App(n, args) => {
            let mut out = Vec::new();
            while out.len() < args.len()
                invariant out.len() <= args.len(), mapped(ys@, a.tv@, b.tv@), ys.len() == i,
                    forall|j: int| 0 <= j < args.len() ==> (#[trigger] args@[j]) < i,
                    forall|j: int| 0 <= j < out.len() ==> #[trigger] out@[j] == ys@[args@[j] as int]
                decreases args.len() - out.len()
            { out.push(ys[args[out.len()] as usize]); }
            proof { assert(out@.map_values(|k: u32| a.tv@[k as int]) =~= args@.map_values(|k: u32| b.tv@[k as int])) by {
                assert forall|j: int| 0 <= j < out.len() implies a.tv@[#[trigger] out@[j] as int] == b.tv@[args@[j] as int]
                    by { assert(ys@[args@[j] as int] < a.tv@.len()); }
            } }
            TyNode::App(ns[*n as usize], out)
        },
    }
}

fn types(a: &mut Arena, b: &Arena, ns: &Vec<u32>) -> (r: Option<Vec<u32>>)
    requires old(a).wire@ ==> b.wire@, old(a).wf(), b.wf(), mapped(ns@, old(a).nv@, b.nv@), ns.len() == b.nv@.len()
    ensures final(a).wf(), final(a).ext(old(a)), final(a).nv == old(a).nv,
        r is None ==> final(a).full(),
        r matches Some(v) ==> v.len() == b.tv@.len() && mapped(v@, final(a).tv@, b.tv@)
{
    proof { reveal(Arena::wf_tys); }
    let mut ids = Vec::new();
    while ids.len() < b.tys.len()
        invariant b.wf(), b.tys.len() == b.tv@.len(), a.wf(), a.ext(old(a)), a.nv == old(a).nv,
            mapped(ns@, a.nv@, b.nv@), ns.len() == b.nv@.len(), mapped(ids@, a.tv@, b.tv@)
        decreases b.tys.len() - ids.len()
    {
        let ghost (prev, old_ids) = (*a, ids@);
        let n = type_node(a, b, ids.len(), ns, &ids);
        let id = a.mk_ty(n);
        proof { a.ext_trans(&prev, old(a)); }
        let id = match id { Some(id) => id, None => return None };
        ids.push(id);
        proof {
            assert(prev.tv@.is_prefix_of(a.tv@));
            append(old_ids, id, prev.tv@, a.tv@, b.tv@);
        }
    }
    Some(ids)
}

// Children precede their parent in the source arena. Process each node once.
pub(super) fn translate(a: &mut Arena, b: &Arena) -> (r: Option<Import>)
    requires old(a).wire@ ==> b.wire@, old(a).wf(), b.wf()
    ensures final(a).wf(), final(a).ext(old(a)), r is None ==> final(a).full(),
        r matches Some(v) ==> v.represents(final(a), b)
{
    let ns = match names(a, b) { Some(x) => x, None => return None };
    let ghost after_names = *a;
    let ys = types(a, b, &ns);
    proof { a.ext_trans(&after_names, old(a)); }
    let ys = match ys { Some(x) => x, None => return None };
    let mut ids = Vec::new();
    proof { reveal(Arena::wf_tms); }
    while ids.len() < b.tms.len()
        invariant b.wf(), b.tms.len() == b.mv@.len(), a.wf(), a.ext(old(a)),
            ns.len() == b.nv@.len(), ys.len() == b.tv@.len(),
            mapped(ns@, a.nv@, b.nv@), mapped(ys@, a.tv@, b.tv@), mapped(ids@, a.mv@, b.mv@),
            b.tty.len() == b.mv@.len(),
            forall|j: int| 0 <= j < b.mv@.len() ==> (#[trigger] b.tty@[j]) < b.tv@.len()
                && b.tv@[b.tty@[j] as int] == type_of(b.mv@[j])
        decreases b.tms.len() - ids.len()
    {
        let i = ids.len();
        let ghost (prev, old_ids) = (*a, ids@);
        proof { reveal(Arena::wf_tms); assert(tm_ok(b.nv@, b.tv@, b.mv@, b.tms@[i as int], i as int)); }
        let n = match b.tms[i] {
            TmNode::Var(n, y) => TmNode::Var(ns[n as usize], ys[y as usize]),
            TmNode::Const(n, y) => TmNode::Const(ns[n as usize], ys[y as usize]),
            TmNode::Comb(f, x) => TmNode::Comb(ids[f as usize], ids[x as usize]),
            TmNode::Abs(v, t) => TmNode::Abs(ids[v as usize], ids[t as usize]),
        };
        proof { assert(tm_val(a.nv@, a.tv@, a.mv@, n) == b.mv@[i as int]); }
        let id = a.mk_tm(n, ys[b.tty[i] as usize]);
        proof { a.ext_trans(&prev, old(a)); }
        let id = match id { Some(id) => id, None => return None };
        ids.push(id);
        proof {
            assert(prev.mv@.is_prefix_of(a.mv@));
            append(old_ids, id, prev.mv@, a.mv@, b.mv@);
        }
    }
    Some(Import { names: ns, types: ys, terms: ids })
}
}
