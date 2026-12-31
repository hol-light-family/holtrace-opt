//! Chooses the names of variables so that the file gets smaller.
//!
//! Two lemmas that state the same thing about `x + y` and about `y + x` write
//! two terms, and with other names it would be one. A lemma about `x0` that is
//! used for `a` needs the INST `x0 := a`, and with other names it would not.
//! Free variables have a meaning only between two INST lines, so their names
//! are ours to choose, except in the named theorems.
//!
//! A *web* is a variable together with all inferences through which it lives
//! under that name. Two webs of one type that meet in an inference need
//! different names. The pass goes through the webs, and gives each the name
//! that saves most bytes given the names of all others:
//! - a term is written once, however many webs it is about, so a name is good
//!   if many terms about this web are then equal to terms that exist;
//! - an INST pair is not written if both sides are the same variable.
//!
//! Which names to try is found in an index of all terms with one web cut
//! out. If the best name is in use where the web lives, the two webs swap
//! names. Each step is counted exactly, and undone if it does not help.
//!
//! Sound because each inference is run again. Webs that reach a named
//! theorem, a definition or an INST_TYPE keep their names.
//!
//! Cost: for each round, near linear in the number of pairs (term, variable
//! in it) and (inference, two variables in it).

mod names;

use crate::outline::Outline;
use crate::pass::{Context, OptionSpec, Pass, Value};
use crate::rebuild::{Rebuild, Rewrite};
use inspect::sets::{Set, Sets, EMPTY};
use inspect::util::{FastMap, NONE};
use inspect::{Hyps, Proof, Result, Rule, Term, Thm, Tm};
use names::Names;

pub struct Rename;

impl Pass for Rename {
    fn name(&self) -> &'static str {
        "rename"
    }
    fn about(&self) -> &'static str {
        "names variables so that more terms are equal and fewer variables have to be instantiated; fewer bytes, for the end"
    }
    fn options(&self) -> &'static [OptionSpec] {
        &[OptionSpec { name: "rounds", default: Value::Int(2), about: "how often to look at each variable" }]
    }
    fn run(&self, p: &mut Proof, o: &Outline, cx: &mut Context) -> Result<Outline> {
        let w = Webs::find(p, o);
        let mut names = Names::new(p, &w, cx.threads);
        names.align();
        for _ in 0..cx.int("rounds") {
            if names.improve() == 0 {
                break;
            }
        }
        cx.counts.add_many("terms that are gone", names.terms_saved.max(0) as u64);
        cx.counts.add_many("pairs that are gone", names.pairs_saved.max(0) as u64);
        let names = names.of_web;
        let mut r = Rebuild::new(p);
        let mut built: Vec<Thm> = Vec::with_capacity(r.originals as usize);
        for i in 0..r.originals {
            r.set_owner(i);
            let new = build(&mut r, &w, &names, &built, i)?;
            built.push(new);
        }
        let (new, counts) = r.finish(&mut Lookup(built), o)?;
        cx.counts.merge(&counts);
        Ok(new)
    }
}

struct Lookup(Vec<Thm>);

impl Rewrite for Lookup {
    fn rewrite(&mut self, _: &mut Rebuild, i: Thm) -> Result<Option<Thm>> {
        Ok(Some(self.0[i as usize]))
    }
}

/// The free variables of terms. A term and its largest part mostly have the
/// same ones, so they are found once for each term.
#[derive(Default)]
struct FreeVars {
    sets: Sets,
    /// NONE if it is not known yet
    of_term: Vec<Set>,
}

impl FreeVars {
    /// Adds the free variables of a nameless term.
    fn with_term(&mut self, set: Set, p: &Proof, t: Tm) -> Set {
        let n = self.of_term(p, t);
        self.sets.union(set, n)
    }
    fn of_term(&mut self, p: &Proof, t: Tm) -> Set {
        if !p.has_vars(t) {
            return EMPTY;
        }
        if let Some(&n) = self.of_term.get(t as usize).filter(|&&n| n != NONE) {
            return n;
        }
        let n = match p.term(t) {
            Term::Var { .. } => self.sets.intern(&[t]),
            Term::App { fun, arg } => {
                let a = self.of_term(p, fun);
                self.with_term(a, p, arg)
            }
            Term::Abs { body, .. } | Term::Lam { body, .. } => self.of_term(p, body),
            _ => EMPTY,
        };
        if self.of_term.len() <= t as usize {
            self.of_term.resize(p.term_count(), NONE);
        }
        self.of_term[t as usize] = n;
        n
    }
}

/// A web; only the representatives of the union-find have names.
type Web = u32;

struct Webs {
    /// union-find
    up: Vec<Web>,
    /// the variables that an inference mentions, with their webs: those of
    /// inference i are at `starts[i]..starts[i + 1]`
    scope: Vec<(Tm, Web)>,
    starts: Vec<usize>,
    vars: FreeVars,
    /// free variables of each theorem
    free_of: Vec<Set>,
    /// the variable of webs that keep it
    kept: FastMap<Web, Tm>,
}

impl Webs {
    fn root(&self, mut w: Web) -> Web {
        while self.up[w as usize] != w {
            w = self.up[w as usize];
        }
        w
    }
    fn root_mut(&mut self, w: Web) -> Web {
        let r = self.root(w);
        let mut x = w;
        while x != r {
            x = std::mem::replace(&mut self.up[x as usize], r);
        }
        r
    }

    fn scope(&self, i: Thm) -> &[(Tm, Web)] {
        &self.scope[self.starts[i as usize]..self.starts[i as usize + 1]]
    }
    fn free(&self, i: Thm) -> &[Tm] {
        self.vars.sets.get(self.free_of[i as usize])
    }
    fn web(&self, i: Thm, x: Tm) -> Option<Web> {
        let s = self.scope(i);
        s.binary_search_by_key(&x, |e| e.0).ok().map(|k| s[k].1)
    }

    fn find(p: &mut Proof, o: &Outline) -> Webs {
        let n = p.len();
        let mut w =
            Webs { up: vec![], scope: vec![], starts: vec![0], vars: FreeVars::default(), free_of: vec![], kept: FastMap::default() };
        let mut keep: Vec<Web> = vec![];
        let mut of_hyps: FastMap<Hyps, Set> = FastMap::default();
        for i in 0..n {
            let (hyps, concl) = p.sequent(i);
            let of_hyps = *of_hyps.entry(hyps).or_insert_with(|| p.hyps(hyps).iter().fold(EMPTY, |s, &h| w.vars.with_term(s, p, h)));
            let free = w.vars.with_term(of_hyps, p, concl);
            let rule = p.rule(i);
            let mut vars = free;
            if rule != Rule::Inst {
                for &j in p.premises(i) {
                    vars = w.vars.sets.union(vars, w.free_of[j as usize]);
                }
                for k in 0..p.term_args(i).len() {
                    let t = p.term_args(i)[k];
                    let t = p.alpha(t);
                    vars = w.vars.with_term(vars, p, t);
                }
                if rule == Rule::Abs {
                    vars = w.vars.with_term(vars, p, p.arg(i, 0));
                }
            }
            for &x in w.vars.sets.get(vars) {
                let web = w.up.len() as Web;
                w.up.push(web);
                w.scope.push((x, web));
            }
            w.starts.push(w.scope.len());
            if rule != Rule::Inst {
                for &j in p.premises(i) {
                    for k in 0..w.free(j).len() {
                        let x = w.free(j)[k];
                        let (a, b) = (w.web(i, x).expect("in scope"), w.web(j, x).expect("in scope"));
                        let (a, b) = (w.root_mut(a), w.root_mut(b));
                        w.up[a as usize] = b;
                    }
                }
            }
            if rule.is_fixed() || rule == Rule::InstType {
                keep.extend(w.scope(i).iter().map(|e| e.1));
            }
            if rule == Rule::InstType {
                keep.extend(w.scope(p.premises(i)[0]).iter().map(|e| e.1));
            }
            w.free_of.push(free);
        }
        let premises = (0..n).filter(|&i| p.rule(i) == Rule::TypeDef).map(|i| o.premises(p, i)[0]);
        for i in o.named.iter().map(|x| x.0).chain(premises) {
            keep.extend(w.free(i).iter().map(|&x| w.web(i, x).expect("in scope")));
        }
        let mut of_var: FastMap<Tm, Web> = FastMap::default();
        let vars: FastMap<Web, Tm> = w.scope.iter().map(|&(x, web)| (web, x)).collect();
        for web in keep {
            let (x, a) = (vars[&web], w.root_mut(web));
            let b = *of_var.entry(x).or_insert(a);
            let b = w.root_mut(b);
            w.up[a as usize] = b;
            w.kept.insert(b, x);
        }
        w
    }
}

fn build(r: &mut Rebuild, w: &Webs, names: &[Tm], built: &[Thm], i: Thm) -> Result<Thm> {
    let rule = r.p.rule(i);
    if rule.is_fixed() {
        return Ok(i);
    }
    let name = |j: Thm, x: Tm| w.web(j, x).map_or(x, |web| names[w.root(web) as usize]);
    let change: Vec<(Tm, Tm)> = w.scope(i).iter().map(|&(x, web)| (x, names[w.root(web) as usize])).filter(|q| q.0 != q.1).collect();
    let premises: Vec<Thm> = r.p.premises(i).iter().map(|&j| built[j as usize]).collect();
    match rule {
        Rule::Inst => {
            let j = r.p.premises(i)[0];
            let old = r.p.pairs(i);
            let mut pairs = vec![];
            for &v in w.free(j) {
                let x = old.iter().find(|q| q.0 == v).map_or(v, |q| q.1);
                let x = r.p.subst(&change, x);
                pairs.push((name(j, v), x));
            }
            r.inst(premises[0], &pairs)
        }
        Rule::Abs => r.infer(Rule::Abs, &[name(i, r.p.arg(i, 0)), premises[0]]),
        Rule::Beta => {
            let (Term::App { arg: v, .. }, Some((_, b))) = (r.p.term(r.p.arg(i, 0)), r.p.dest_eq(r.p.concl(i))) else {
                return Err("BETA without a redex".into());
            };
            let b = r.p.subst(&change, b);
            let v = name(i, v);
            let f = r.p.abs(v, b);
            let t = r.p.app(f, v);
            r.infer(Rule::Beta, &[t])
        }
        Rule::Refl | Rule::Assume => {
            let t = r.p.subst(&change, r.p.arg(i, 0));
            r.infer(rule, &[t])
        }
        _ => r.same_rule(i, &premises),
    }
}

#[cfg(test)]
mod tests;
