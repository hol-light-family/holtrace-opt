//! Finds a rule by its goal: a trie over the conclusions of the rules that
//! were entered. Among those that fit, the most specific one wins: from left
//! to right, a constant or application of the pattern goes before a variable.
//! Among equal patterns the latest wins.

use crate::format::Family;
use crate::goal::Side;
use crate::lemma::Lemma;
use inspect::util::FastMap;
use inspect::{Proof, Term, Thm, Tm};
use std::rc::Rc;

/// A way to use a theorem as a rule.
#[derive(Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord, Debug)]
pub struct Use {
    pub family: Family,
    /// the number of premises
    pub premises: u32,
    pub lemma: Thm,
}

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum Token {
    Const(Tm),
    Bound(u32),
    App,
    Lam,
}

#[derive(Default)]
struct Node {
    next: FastMap<Token, u32>,
    /// the next node if the pattern has a variable here
    variable: Option<u32>,
    rule: Option<Rule>,
}

struct Rule {
    rule: Use,
    lemma: Rc<Lemma>,
    pattern: Tm,
}

pub struct Net {
    /// the first ones are the roots, one for each `Side`
    nodes: Vec<Node>,
}

impl Default for Net {
    fn default() -> Self {
        Net { nodes: (0..3).map(|_| Node::default()).collect() }
    }
}

/// The token of a term and the parts that are still to be compared, None for
/// a variable.
fn split(p: &Proof, t: Tm) -> Option<(Token, [Option<Tm>; 2])> {
    Some(match p.term(t) {
        Term::Var { .. } => return None,
        Term::Const { .. } => (Token::Const(t), [None, None]),
        Term::Bound { index, .. } => (Token::Bound(index), [None, None]),
        Term::App { fun, arg } => (Token::App, [Some(arg), Some(fun)]),
        Term::Lam { body, .. } | Term::Abs { body, .. } => (Token::Lam, [Some(body), None]),
    })
}

impl Net {
    /// Enters a rule under a pattern, a named term.
    pub fn enter(&mut self, p: &mut Proof, side: Side, pattern: Tm, rule: Use, lemma: Rc<Lemma>) {
        let mut at = side as u32;
        let mut todo = vec![p.alpha(pattern)];
        while let Some(t) = todo.pop() {
            let new = self.nodes.len() as u32;
            let node = &mut self.nodes[at as usize];
            at = match split(p, t) {
                Some((token, parts)) => {
                    todo.extend(parts.into_iter().flatten());
                    *node.next.entry(token).or_insert(new)
                }
                None => *node.variable.get_or_insert(new),
            };
            if at == new {
                self.nodes.push(Node::default());
            }
        }
        self.nodes[at as usize].rule = Some(Rule { rule, lemma, pattern });
    }

    /// The first rule whose pattern fits the term `t`. At the end this also
    /// compares what the net does not: types, repeated variables and bound
    /// names.
    pub fn find(&self, p: &mut Proof, side: Side, t: Tm) -> Option<Use> {
        let form = p.alpha(t);
        self.search(p, side as u32, &mut vec![form], &|r| r.lemma.fits(p, r.pattern, t))
    }

    /// If nothing is found, `todo` is left as it was.
    fn search(&self, p: &Proof, at: u32, todo: &mut Vec<Tm>, fits: &impl Fn(&Rule) -> bool) -> Option<Use> {
        let node = &self.nodes[at as usize];
        let Some(t) = todo.pop() else { return node.rule.as_ref().filter(|r| fits(r)).map(|r| r.rule) };
        if let Some((token, parts)) = split(p, t) {
            if let Some(&next) = node.next.get(&token) {
                let len = todo.len();
                todo.extend(parts.into_iter().flatten());
                if let Some(u) = self.search(p, next, todo, fits) {
                    return Some(u);
                }
                todo.truncate(len);
            }
        }
        if let Some(u) = node.variable.and_then(|next| self.search(p, next, todo, fits)) {
            return Some(u);
        }
        todo.push(t);
        None
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn the_most_specific_and_then_the_latest_rule_wins() {
        let mut p = Proof::new();
        let b = p.bool_ty;
        let bb = p.fun_ty(b, b);
        let mut var = |s: &str, ty| {
            let n = p.name(s);
            p.var(n, ty)
        };
        let (x, y, f, g) = (var("x", b), var("y", b), var("f", bb), var("g", bb));
        let same = p.eq(x, x);
        let truth = p.eq(same, same);
        let any = p.eq(x, y);
        let left = p.eq(same, y);
        let fx = p.app(f, x);
        let (id, id2) = (p.abs(x, x), p.abs(y, y));
        let family = Family { hyps: false, equation: false, terms_first: false };
        let mut n = Net::default();
        let mut enter = |p: &mut Proof, t| {
            let lemma = p.refl(t).unwrap();
            let l = Rc::new(Lemma::new(p, lemma));
            n.enter(p, Side::Left, t, Use { family, premises: 0, lemma }, l);
            Some(lemma)
        };
        let _first = enter(&mut p, any);
        let special = enter(&mut p, left);
        let applied = enter(&mut p, fx);
        let latest = enter(&mut p, any);
        let identity = enter(&mut p, id);
        let mut find = |t| n.find(&mut p, Side::Left, t).map(|u| u.lemma);
        assert_eq!(find(truth), special);
        assert_eq!(find(same), latest);
        assert_eq!(find(fx), applied);
        assert_eq!(find(x), None);
        // same pattern up to bound names, but it would prove something else
        assert_eq!((find(id), find(id2)), (identity, None));
        assert_eq!(n.find(&mut p, Side::Right, truth), None);
        // a variable that occurs twice must have one value
        let mut n = Net::default();
        let lemma = p.refl(same).unwrap();
        let l = Rc::new(Lemma::new(&mut p, lemma));
        n.enter(&mut p, Side::Left, same, Use { family, premises: 0, lemma }, l);
        let gx = p.app(g, x);
        let other = p.eq(fx, gx);
        assert_eq!(n.find(&mut p, Side::Left, other), None);
        assert!(n.find(&mut p, Side::Left, truth).is_some());
    }
}
