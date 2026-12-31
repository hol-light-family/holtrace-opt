# HOLTrace-c: an experimental compact format for HOL Light proof traces

**NOTE:** Experimental software. Code, documentation and specifications need further review and may have bugs.

HOLTrace-c is an experimental format for HOL Light proof traces. A checker
can replay one record at a time and apply its inferences to the HOL kernel.
Macro calls use previously declared bodies, and theorem references use
earlier results. The file specifies the inferences, so a checker can replay
the proof independently of the tactics that produced it.

`holtrace-opt compact` converts a recorded ordinary trace. `validate` checks
compact records directly, and `expand` writes the primitive inferences as
HOLTrace 1. Keep the original trace because the experimental format may change.

HOLTrace-c was developed for `holtrace-opt` and builds on Daniel J. Bernstein's
HOLTrace format. This reference assumes familiarity with HOL Light's terms,
sequents and ten primitive rules.
[HOLTrace](https://holtrace.cr.yp.to/) · [Comparison with HOLTrace 1](../../docs/holtrace-c-vs-1.html)

## Traces and replay

HOL Light accepts a theorem only as the result of a primitive rule, an axiom
or a definition. A trace lists these steps in order, with the types and terms
that they need. A *reader* starts with the primitive types and constants of
HOL and carries out the steps with a kernel. This is a *replay*. It ends with a list of named theorems
and with the axioms and definitions behind them.

Declaration lines add types, terms, axioms and definitions.
A proof line holds a *proof expression*, a program in prefix
notation with one character for each rule. For example, `=vAB` stands for
`TRANS A B` if `A` and `B` are expressions for the two premises.

An expression can omit terms fixed by the surrounding rule. Before the reader evaluates a part of it,
it often knows something about the result: after `A` has given `⊢ s = t`, the
second premise of `TRANS` has to have the form `⊢ t = ..`. This knowledge is
the *goal* of the part. `r`, the symbol for `REFL`, needs no argument if its
goal is `⊢ t = ..`.

Theorems used as rules, recall and macros also save space.

- A theorem can serve as a rule. Its premises follow, and matching finds most
  values of its variables.
- `.` stands for a theorem that was proved before and that the goal
  identifies.
- *Macros* name pieces of expressions that occur often.

The checker applies the kernel rules during replay. The resulting sequents
follow from the recorded declarations.

## A compact proof of `T`

This complete file has 130 bytes and proves the theorem `⊢ T`.
`holtrace-opt` wrote it from a recording of HOL Light. The column on the
right is not part of the file.

```text
HOLTrace-c 10000         first line
b0 bool                  type 0: bool
b2 0 0 fun               type 1: bool->bool
b2 0 1 fun               type 2: bool->bool->bool
b2 1 0 fun               type 3: (bool->bool)->bool
b2 1 3 fun               type 4: (bool->bool)->(bool->bool)->bool
c2 =                     term 0: the constant = of type 2
d0 T                     term 1: the variable T of type bool
c4 =                     term 2: the constant = of type 4
d0 p                     term 3: the variable p of type bool
:@@%0%1@@%2*\%3%3~1      terms 4 and 5, see below
C5 T                     theorem 0: |- T = ((\p. p) = (\p. p))
=qy-1r                   theorem 1: |- T
/1 Truth                 theorem 1 has the name Truth
```

`b` declares a type operator with its arguments, `c` a constant, and `d` a
variable. The line with `:` declares a term, in prefix notation:

| Text | Meaning |
| --- | --- |
| `@@%0%1` | `=` applied to `T`. `@` is application, and `%n` is term n |
| `@@%2` | The other `=`, whose two arguments follow |
| `*\%3%3` | `\p. p`. The `*` in front makes it term 4 |
| `~1` | The latest term again, `\p. p` |

The whole term gets the next number, 5: `T = ((\p. p) = (\p. p))`. `C5 T`
defines the constant `T` by it, and theorem 0 is the definition.

`=qy-1r` proves theorem 1. The reader works from left to right:

| Text | Goal | Result |
| --- | --- | --- |
| `q` | none | `EQ_MP`, equation first. Both premises follow |
| `y` | none | `SYM` of the theorem that follows |
| `-1` | none | The latest theorem: `⊢ T = ((\p. p) = (\p. p))` |
| | | `y` gives `⊢ ((\p. p) = (\p. p)) = T` |
| `r` | `⊢ (\p. p) = (\p. p)` | `REFL (\p. p)`. The goal is the left side of the equation, so no term is written |
| | | `q` gives `⊢ T` |

## File structure

A file is a sequence of lines. Each line ends with LF (byte 10), also the last
one. Empty lines are not allowed.

The first line is `HOLTrace-c`, a blank and a number N. N is the number of
recent results that the symbol `.` searches, see [Recall](#recall).

The first character of every other line is its kind:

| Line | Effect |
| --- | --- |
| `a<name>` | Declares a type variable |
| `b<n> <type> .. <type> <name>` | Declares the type operator `name` applied to n types |
| `c<type> <name>` | Declares a constant of this type |
| `d<type> <name>` | Declares a variable of this type |
| `:T` | Declares the term that the term expression T describes |
| `X<term>` | Axiom |
| `C<term> <name>` | Definition of a constant |
| `A<type> <term> <theorem> <names>` | Definition of a type |
| `D<n>` | Second theorem of type definition n |
| `=E` | Declares the theorem that the proof expression E proves |
| `/<theorem> <name>` | Gives a theorem a name |
| `!B` | Declares a macro |
| `M#<theorem>` | Declares the implication for modus ponens |
| `NTTT` | Declares the functions for binary digits |

### Numbers

All numbers are nonnegative integers below 2³², written in base 32 with the
digits `0` to `9` and `A` to `V`. For example, `V` is 31, `10` is 32, and
`10000` is 1,048,576. A number has at least one digit. It ends before the
first character that is not a digit, so `%0%1` needs no separator.

In the lines `a` to `d`, `X`, `C`, `A`, `D` and `/`, a single blank after a
number belongs to the number and is skipped. A writer puts it there if
another number or a name follows. The other lines contain no blanks.

### Names

Name fields follow ordinary HOLTrace. A name at the end of a line contains one
or more printable ASCII bytes (32 to 126), including blanks. In `d0 x`, the
blank belongs to the number and the name is `x`. Type definitions separate
their names with `]`. Each theorem name occurs at most once.

### Counters

Types, terms, theorems, type definitions and macros each have a counter that
starts at 0. A declaration gets the present value of its counter, which then
increases by 1. The first line `b0 bool` declares type 0, and the first line
that declares a term declares term 0, whatever stands between them.

Inside expressions, `*` also declares a term or theorem, see
[Existing theorems](#existing-theorems) and [Terms and types](#terms-and-types).

A reference names a declaration that comes before it. Two declarations may
declare the same object. They get different numbers, but the objects are
equal.

## Declarations

### Types and atoms

At the start, the type operators `bool` and `ind` without arguments and `fun`
with two arguments exist, and the constants `=` of type `A->A->bool` and `@` of
type `(A->bool)->A`. They still need lines `b` and `c` to get numbers.

- `b` requires an existing operator with this number of arguments.
- `c` requires an existing constant, and a type that is an instance of its
  general type.
- `a` declares a type variable by name.
- `d` requires a previously declared type. Variables with the same name and
  different types are different.

### Axioms and definitions

`X<term>` asserts a term p of type `bool` and declares `⊢ p`.

`C<term> <name>` takes a term `v = t`, where v is a variable called `name`. No
constant `name` may exist, t must have no free variables, and every type
variable in t must occur in the type of v. The line creates the constant c
with this name and type, and declares the theorem `⊢ c = t`.

`A<type> <term> <theorem> <names>` defines a type by a nonempty predicate. The
term P has no free variables. The theorem is `⊢ P w`, without hypotheses,
where w has the given type. `names` has the form

```text
]TYPE]ABS]REP]A1]..]An]
```

`TYPE` is a new type operator, `ABS` and `REP` are two different new
constants, and `A1` to `An` are the names of the type variables in P, sorted
by bytes. With ty for the given type and T for the type `TYPE` applied to these
variables, the line creates `ABS : ty->T` and `REP : T->ty`. It declares the
theorem `⊢ ABS (REP a) = a` for a variable a of type T.

`D<n>` declares the second theorem of type definition n:
`⊢ P r = (REP (ABS r) = r)` for a variable r of type ty.

`/<theorem> <name>` names a theorem. A theorem may have several names, but one
name must not stand for two theorems. The named theorems, the axioms and the
definitions are the result of a replay.

### Implication for modus ponens

HOL Light defines `==>`, so its kernel has no rule for it. `M#n` tells the
reader about it: theorem n has the form

```text
[p] |- (p OP q) = q
```

for a constant OP and two different variables p and q of type `bool`, with p
as the only hypothesis. From then on, *the implication* is OP. The derived
rules below use theorem n to prove

```text
MP:  from G |- a OP b and H |- a, conclude G, H |- b
```

A file has at most one line `M`. It precedes every step that needs an
implication.

### Binary digits

`NTTT` has three term expressions: a function for the digit 0, a function for
the digit 1, and the empty numeral. In HOL Light these are `BIT0`, `BIT1` and
`_0`. A file has at most one line `N`, before the first numeral.

## Terms and types

A term expression describes a term in prefix notation. T stands for a term
expression.

| Symbol | Term |
| --- | --- |
| `%n` | Term n |
| `~n` | The term n places back; `~1` is the latest one |
| `@TT` | Application of the first term to the second. The types must fit |
| `\TT` | Abstraction. The first term must be a variable |
| `*T` | T, which also gets the next number |
| `$n` | An assumption in scope, see [Assumptions](#assumptions-in-scope) |
| `Xn` | The numeral n |
| `YnT` | 30 binary digits in front of the numeral T |

`*T` gets its number after T is complete, so inner terms come first. Numbers
that `*` gives count for all later references, also in the same line.

`Xn` writes n in binary and applies a digit function for each digit. The lowest
digit is outermost: `X6` is `BIT0 (BIT1 (BIT1 _0))`, and `X0` is `_0`. `YnT`
puts the 30 lowest digits of a larger numeral in front of T, for n below 2³⁰.
It always applies 30 functions, also for leading zeros.

A type inside an expression is `&n`, type n.

## Proof expressions

A proof expression is a symbol, for some symbols a number, and then the
arguments. No brackets are needed, because the symbol and the goal determine
the arguments that follow. These symbols, and no others, have a number:

```text
# - s o t a i j k l { } [ ] % ~ $ X Y & !
```

The reader evaluates an expression from left to right, and each part before
the next one. The order matters, because results of one part appear in the
goals of later parts, `*` gives out numbers, and `.` finds recent results.

### Goals

Every proof expression is evaluated with a goal:

| Goal | Knowledge about the theorem |
| --- | --- |
| *none* | Nothing |
| *left t* | The conclusion is an equation with the left side t |
| *right t* | The conclusion is an equation with the right side t |
| *whole t* | The conclusion is t |
| *shape t* | The conclusion is t, except for names of bound variables |

The expression after `=` has the goal *none*.

Except in *shape*, the term t has the bound names of the theorem. *shape*
arises only from hypotheses, because kernels may forget the bound names there.
Only `.` uses such a goal, and `*`, macros and `u` as a premise pass it on.
**Every other symbol treats *shape* as *none*.**

A goal is a hint. The reader does not compare the result with it. If the
result is another theorem, a later rule usually fails. If none does, the file
proves something else than its author wanted.

### Primitive rules

In the tables, E stands for a proof expression, T for a term expression and Y
for a type. *Equation* means the constant `=` applied to two terms. The column
on the right gives the arguments in the order in which they stand in the file,
each with its goal.

| Symbol | Result | Arguments |
| --- | --- | --- |
| `r` | `REFL t` | Goal *left t* or *right t*: nothing. *whole l = r*: nothing, and t is l. Otherwise T for t |
| `u` | `ASSUME t` | Goal *whole t*: nothing. Otherwise T for t |
| `b` | `⊢ (\v. s) x = s[x/v]` | Goal *left t*: nothing; t is the left side. *whole l = r*: nothing; l is the left side. Otherwise T for the left side |
| `e` | `MK_COMB` | E for the functions, E for the arguments, see below |
| `f` | `ABS` | E for the bodies, see below |
| `v` | `TRANS A B` | E for A and E for B, see below |
| `w` | `TRANS A B` | E for B, then E for A, see below |
| `p` | `EQ_MP A B` | See below. With goal *whole*, A comes first |
| `q` | `EQ_MP A B` | See below. With goal *whole*, B comes first |
| `z` | `DEDUCT_ANTISYM_RULE A B` | E for A, then E for B, see below |
| `s<n>` | `INST` | E with goal *none*, then n pairs `TT`: a variable and its value |
| `o<n>` | HOLTrace 1 `INST` | Same operands as `s<n>`, retaining all pairs for binder renaming |
| `t<n>` | `INST_TYPE` | E with goal *none*, then n pairs `YY`: a type variable and its value |

`b` allows any argument x, as `BETA_CONV` does. The reader proves the primitive
case `(\v. s) v = s` and instantiates v with x. If x is v, it leaves out the
instantiation.

Each pair in `s` or `o` gives a variable and a replacement of the same
type. Each pair in `t` gives a type variable and a replacement type.
The first pair for a variable determines its replacement. When choosing a
fresh binder name, `o` also examines later pairs, as HOLTrace 1 does. For example, under `\y. y = x`, the
pairs `x := z, x := y` give `\y. y = z` with `s` and `\y'. y' = z` with
`o`. A later exact-goal lookup can distinguish these binder names.

The other rules hand parts of their goal to their premises. m always stands
for the middle term, taken from the premise that has just been proved.

| Symbol | Goal | Arguments with their goals |
| --- | --- | --- |
| `e` | *left f x* | *left f*, then *left x* |
| | *right f x* | *right f*, then *right x* |
| | *whole f x = g y* | *whole f = g*, then *whole x = y* |
| | *none* | *none*, then *none* |
| `f` | *left \v. s* | *left s* |
| | *right \v. s* | *right s* |
| | *whole (\v. s) = (\v. t)* | *whole s = t* |
| | *whole (\v. s) = (\w. t)*, with v and w different | *left s* |
| | *none* | T for the variable v, then *none* |
| `v` | *left l* | A: *left l*, then B: *left m* |
| | *whole l = r* | A: *left l*, then B: *whole m = r* |
| | *right r* | B: *right r*, then A: *right m* |
| | *none* | A: *none*, then B: *left m* |
| `w` | *whole l = r* | B: *right r*, then A: *whole l = m* |
| | any other | B: *none*, then A: *right m* |
| `p` | *whole t* | A: *right t*, giving `⊢ m = t`; then B: *whole m* |
| | any other | B: *none*, giving `⊢ m`; then A: *left m* |
| `q` | *whole t* | B: *none*, giving `⊢ m`; then A: *whole m = t* |
| | any other | A: *none*, giving `⊢ m = ..`; then B: *whole m* |
| `z` | *whole l = r* | A: *whole l*, then B: *whole r* |
| | *left l* | A: *whole l*, then B: *none* |
| | any other | A: *none*, then B: *none* |

If the goal does not have the form that the table shows, for example *left t*
for `e` where t is no application, the file is invalid. The bound variable of
the abstraction that `f` proves is always v.

### Derived rules

These symbols stand for a few primitive steps. The reader may take any steps
that give the same conclusion, with the same bound names, and the same
hypotheses.

`y` is `SYM`. It has one argument, E. The goals *left t*, *right t* and
*whole l = r* become *right t*, *left t* and *whole r = l*.

`x` turns an equation over at both ends. From C: `⊢ a = b`, T: `⊢ a = r` and
D: `⊢ r = s` it concludes `⊢ b = s`.

| Goal | Arguments with their goals |
| --- | --- |
| *left b* | C: *right b*, then T: *left a*, then D: *left r* |
| *whole b = s* | C: *right b*, then T: *left a*, then D: *whole r = s* |
| *right s* | D: *right s*, then T: *right r*, then C: *left a* |
| *none* | C: *none*, then T: *left a*, then D: *left r* |

After the first theorem, a is the left side of C (or of T for *right s*), and r
is the right side of T (or the left side of D for *right s*).

`h` and `g` are `PROVE_HYP A B`: from `G ⊢ p` and `H ⊢ q` they conclude
`G ∪ (H − p) ⊢ q`. If p is no hypothesis of B, the hypotheses G are added all
the same.

| Symbol | Arguments with their goals |
| --- | --- |
| `h` | A: *none*, then B: the goal of `h` |
| `g` | B: the goal of `g`, then `$n`, then A. A proves hypothesis n of B |

`$n` in `g` is a number and no term. It counts the hypotheses of B from 0 in the
[order of hypotheses](#order-of-hypotheses). The goal for A is *whole t* if
this hypothesis t contains no abstraction, and *shape t* if it does.

`a`, `m` and `n` are modus ponens with the implication OP that `M` declares.

| Symbol | Arguments with their goals |
| --- | --- |
| `a<n>` | E: *none*. Then n times: from `⊢ p OP q`, the argument for p with goal *whole p*, and MP |
| `m` | The premise `⊢ p`: *none*. Then `⊢ p OP q`: *none* |
| `n` | The premise `⊢ p`: *none*. Then `⊢ p OP q`: *whole p OP t* if the goal is *whole t*, else *none* |

### Existing theorems

| Symbol | Result |
| --- | --- |
| `#n` | Theorem n |
| `-n` | The theorem n places back; `-1` is the latest one |
| `.` | A theorem that the goal identifies, see [Recall](#recall) |
| `*E` | E, evaluated with the same goal. It also becomes the next theorem |
| `_E` | E, evaluated with the goal *none* |

### Assumptions in scope

`$n` in a term expression is a term that the surrounding rules supply, so that
`ASSUME` of a large statement does not have to write it. The reader keeps these
terms on a stack, and `$0` is the innermost one.

- `h`: while B is evaluated, the conclusion of A is on the stack.
- `z`: while B is evaluated, the conclusion of A is on the stack. If the goal
  is *whole l = r*, r is on the stack while A is evaluated.

The evaluation of a lemma or a premise inside A or B sees the same stack. At
the start of a line, the stack is empty.

### Recall

`.` finds a theorem by its conclusion. The *keys* of a theorem are both sides
of its conclusion if this is an equation, and otherwise the whole conclusion. A
left side, a right side and a whole statement are different kinds of keys.

The reader records theorems in two places:

- *Recent results.* When one of the symbols

  ```text
  e f v w p q z s o t y h g x a m n i j k l { } [ ] ; ,
  ```

  has been evaluated, its result is recorded. The other symbols do not record
  their result. A rule after `;` is recorded once. The steps inside a derived
  rule do not count. Premises are therefore recorded before their conclusion.
- *Numbered theorems.* Every theorem is recorded when it gets its number.

The goal determines one key:

| Goal | Key |
| --- | --- |
| *left t* | t as a left side |
| *right t* | t as a right side |
| *whole t*, *shape t* | The left side of t as a left side, if t is an equation, else t as a whole statement |
| *none* | None; the file is invalid |

The search takes the **latest** recent result with this key. If it is among the
last N recorded results and agrees with the whole goal, it is the result of
`.`. Otherwise the search takes the latest numbered theorem with this key. If
this one does not agree with the goal, the file is invalid. The search never
goes on to older theorems with the same key.

Terms are compared exactly, with their bound names. For the goal *shape t*, both
the key and the goal are compared up to the names of bound variables.

## Theorems as rules

`i<n>` and seven related symbols use a theorem L, the *lemma*, as a rule with n
premises. The reader finds the variables of L by matching and removes the
premises by cuts.

For example, let L be the theorem

```text
|- m <= n ==> n <= p ==> m <= p
```

Then `j2LAB` with the goal *whole a <= b* is a use of L with two premises. The
goal gives m and p. The premise A has the goal *none*, because n is not known
yet. If it proves `⊢ a <= c`, then n is c, and B has the goal *whole c <= b*.

### Symbols for lemmas

The argument L comes first, as a proof expression with goal *none*. The eight
symbols differ in three respects:

| Symbol | Hypotheses of L are premises | L concludes an equation | Written terms |
| --- | --- | --- | --- |
| `i<n>` | yes | | after the premises |
| `j<n>` | no | | after the premises |
| `k<n>` | yes | | before the premises |
| `l<n>` | no | | before the premises |
| `{<n>` | yes | yes | after the premises |
| `}<n>` | no | yes | after the premises |
| `[<n>` | yes | yes | before the premises |
| `]<n>` | no | yes | before the premises |

### Premises and conclusion

The *statements* of the n premises are, in this order:

1. for `i`, `k`, `{` and `[`: all hypotheses of L, in the
   [order of hypotheses](#order-of-hypotheses);
2. as many antecedents of L as are needed to reach n premises. If L concludes
   `p1 OP p2 OP .. q`, these are p1, p2 and so on;
3. for `{`, `}`, `[` and `]`: the left side a of the equation `a = b` that
   remains after the antecedents.

The *conclusion* c is the rest of the conclusion of L, or b in case 3. The file
is invalid if n is too small for the hypotheses and the equation, or if L does
not have so many antecedents.

The *variables* of L are its free variables, in the order in which they first
occur in its conclusion and then in its hypotheses. Terms are read from left to
right, the function before its argument. Type variables are not instantiated.

### Evaluation of a use

1. Match c with the goal. For *whole t*, match c with t. For *left t* and
   *right t*, match this side of c with t if c is an equation, and do nothing if
   it is not. For *none*, do nothing.
2. For `k`, `l`, `[` and `]`, read a term expression for every variable that
   has no value, in the order of the variables. The term must have the type of
   the variable.
3. Read the premises. Take the first one in the list of statements of which
   something is known. If there is none, take the first one. Evaluate it, match
   its statement with its conclusion, and repeat.
4. For the other four symbols, read a term expression for every variable that
   still has no value, in the order of the variables. Again, the types must
   agree.
5. Instantiate L with the values, move its antecedents to the hypotheses, and
   remove each premise with a cut.

*Matching* a pattern with a term gives values to variables of L that have none
yet. The reader walks the pattern from left to right and takes, for the first
free occurrence of such a variable, the term at the same place. The file is
invalid if this place does not exist or if the type differs. The reader does
not compare anything else, not even other occurrences of the same variable.
Step 5 finds out whether the values are right.

*Knowledge about a premise* depends on the variables that have a value at this
moment. The first line that applies gives the goal of the premise:

| Condition | Goal |
| --- | --- |
| All variables of the statement s have values, and s is no hypothesis with an abstraction | *whole s* |
| All variables of s have values, and s is a hypothesis with an abstraction | *shape s* |
| s is an equation, and all variables of its left side l have values | *left l* |
| s is an equation, and all variables of its right side r have values | *right r* |
| Otherwise | *none* |

In the goal, the variables are replaced by their values. The lines for *left*
and *right* do not apply to a side of a hypothesis that contains an
abstraction. In all of these lines, "abstraction" means one in L itself, before
its variables are replaced; abstractions inside the values do not count. Any goal except *none* means that something is known. A statement
without variables is always known.

**A premise written `u`** that belongs to a hypothesis of L stays a hypothesis.
With goal *whole* or *shape*, nothing follows. With another goal, a term
expression for the statement follows. For all other premises, `u` is the
ordinary symbol for `ASSUME`.

Step 5 in detail: let L' be the instance of L in which the antecedents among the
premises are hypotheses. For each premise that has a proof, in the order of the
list of statements, L' becomes `PROVE_HYP premise L'`. For `{`, `}`, `[` and
`]`, the last premise is instead the second premise of `EQ_MP` with the
equation of L'. A premise that proves something else than its statement leaves
the hypothesis in place or makes `EQ_MP` fail.

### Rule table

`;` in front of one of the eight symbols, as in `;j1#5E`, enters this use of the
lemma in a table. `,` stands for a use from the table that fits the goal. It
takes the place of the symbol, the number and L. The premises and terms
follow it as usual.

`;` needs a goal that gives the conclusion c a *pattern*:

| Goal of `;` | Pattern |
| --- | --- |
| *left t* or *whole t*, c an equation | The left side of c, as a left side |
| *right t*, c an equation | The right side of c, as a right side |
| *whole t*, c no equation | c, as a whole statement |
| Any other | None; nothing is entered |

An entry consists of the symbol after `;`, its number n, the theorem L and the
pattern. It is made after L is evaluated and before the premises are read, so
these can use it.

Two patterns of the same kind collide if they are equal once all free variables
are replaced by one placeholder and the names and types of bound variables are
removed. Constants with different types are different. The later entry then
replaces the earlier one.

`,` looks for the key that [Recall](#recall) uses for the goal, among the
patterns of the same kind. The goals *none* and *shape* have no result here. A
pattern *fits* a term if the term results from replacing the free variables of
the pattern:

- all occurrences of a variable stand for the same term, of its type;
- everything else is equal, with the names and types of bound variables.

A term for a variable may mention bound variables. The use fails later in this
case.

If several patterns fit, the reader compares two of them from left to right,
function before argument. At the first place where one has a free variable and
the other has a constant, an application, an abstraction or a bound variable,
the other one wins. If no pattern fits, the file is invalid.

## Macros

`!B` declares a macro. B is a sequence of symbols, each with its number if it
has one. It does not have to be a complete expression. In any expression, `!n`
stands for the body of macro n.

`?` in a body stands for an argument. The arguments follow the call, in the
order of the `?` in the body. For example, let macro 0 have the body `py?#7`.
Then `!0E` stands for `pyE#7`.

A `?` stands for one complete proof expression, term expression or type. It can
also stand for `$n` in `g`, for a premise of a lemma, or for the use of a lemma
after `;`. The goal at the place of the `?` applies. A body can end in the
middle of an expression, which then continues after the call and its
arguments. A body can contain calls, and the arguments of such a call can
contain `?`. This `?` belongs to the body in which it is written.

A reader can keep a stack of positions. For `!n` it puts the start of the body
on the stack. For `?` it sets the innermost position aside, reads the argument
at the position below, and continues in the body.

A body may call macros that are declared later, but at the time of a call the
macros it reaches must exist. No macro may reach itself through calls in
bodies. A macro may be called in its own argument, as in `!0!0E`.

## A proof using lemmas

This line proves `⊢ (!) P ==> P x`, the lemma behind HOL Light's `SPEC`. It comes
from a file with some lemmas of `bool.ml`:

```text
=}1-Oz}1#J-1@%V%O!0
```

It refers to these declarations:

| Reference | Meaning |
| --- | --- |
| `-O` | `⊢ ((p /\ q) = p) = (p ==> q)`, which follows from the definition of `==>` |
| `#J` | `[p] ⊢ q = (p /\ q)` |
| `-1` | `[(!) P] ⊢ P x` |
| `#A` | `[P /\ Q] ⊢ P` |
| `%V`, `%O` | The constant `!` and the variable `P` |
| `!0` | The macro with the body `i1#Au$0` |

The reader evaluates it from left to right:

| Text | Evaluation |
| --- | --- |
| `}1-O` | The lemma is an equation. Its one premise is the left side, `(p /\ q) = p`. Nothing is known about p and q, so the premise has the goal *none* |
| `z` | `DEDUCT_ANTISYM_RULE` of the next two theorems |
| `}1#J` | The lemma is an equation. Its premise is the left side `q`; its hypothesis `p` stays |
| `-1` | The premise. It gives q the value `P x`. p is still unknown |
| `@%V%O` | The term for p: `(!) P`. The result is `[(!) P] ⊢ (!) P /\ P x`. Its conclusion is now in scope as `$0` |
| `!0` | Stands for `i1#Au$0` |
| `i1#A` | The one premise is the hypothesis `P /\ Q`. Nothing is known about it |
| `u$0` | The hypothesis stays. Its statement is the term `$0`, which gives P and Q the values `(!) P` and `P x`. The result is `[(!) P /\ P x] ⊢ (!) P` |
| | `z` gives `⊢ ((!) P /\ P x) = (!) P` |
| | This is the premise of `}1-O`. It gives p and q the values `(!) P` and `P x`. The result is `⊢ (!) P ==> P x` |

## Kernel conventions

The goals contain terms with their bound names, so all readers have to choose
the same names. They are those of HOL Light's kernel, `fusion.ml`:

- `REFL`, `ASSUME`, `ABS`, `MK_COMB`, `BETA` and `DEDUCT_ANTISYM_RULE` keep the
  terms of their arguments and premises as they are.
- `TRANS` takes the left side from the first premise and the right side from
  the second. `EQ_MP` takes the right side of the equation. The middle terms
  may differ in bound names.
- `INST` and `INST_TYPE` rename a bound variable only if it would capture a
  variable. Then they add primes to its name until it captures none. The
  functions `vsubst`, `inst` and `variant` in `fusion.ml` define the details.
- The goals of premises come from the same substitution, `vsubst`.

Hypotheses form a set up to the names of bound variables. A reader must not let
the bound names in a hypothesis influence anything. The goal *shape* and the
`u` for premises exist for this reason.

### Order of hypotheses

`g`, `i`, `k`, `{` and `[` number hypotheses in the order of HOL Light's function
`alphaorder`. It compares two terms from left to right:

- Constants come before variables, variables before applications, and these
  before abstractions.
- Two constants, or two free variables, compare by name and then by type.
- A bound variable comes before a free one. Of two bound ones, the one with the
  innermost binder comes first.
- Two applications compare by function and then by argument.
- Two abstractions compare by the type of the variable and then by the body.

Names compare byte by byte, and a proper prefix comes first. A type variable
comes before every other type. Type variables compare by name, and other types
by the name of the operator and then by the arguments from left to right.

## Invalid files

A reader rejects a file in these cases:

- The first line is not `HOLTrace-c`, a blank and a number, or a later line is
  empty or has an unknown kind.
- The last line does not end with LF.
- The body of a macro has an unknown symbol, even if nothing uses the macro.
- A theorem has an empty name or the name of an earlier theorem.
- The type or a type variable in a line `A` is not that of the definition.
- The number after `Y` is 2^30 or more, or there is a second line `M` or `N`.
- A number is missing or too large, or a reference has no target.
- An expression ends too early, or text or an unfinished macro is left at the
  end of a line.
- A symbol stands at a place for another kind, such as a term in the place of a
  proof.
- A rule of the kernel, a declaration or a derived rule does not apply.
- A goal does not have the form that its symbol needs, and no written argument
  can take its place.
- `.` or `,` finds nothing, or `$n` exceeds the assumptions in scope.
- A use of a lemma has too many or too few premises, or matching fails.
- A macro reaches itself, or `?` stands outside a macro.
- A derived rule needs the implication before the line `M`, or a numeral
  the digits before the line `N`.

## Trusted parts

With a sound kernel, the replayed inferences establish that the named
sequents follow from the recorded axioms and definitions. Compare those
sequents and declarations with the intended ones before relying on the
result.

An expander can instead produce ordinary instructions for an independent
checker to replay. The proof check takes place when that checker runs the
instructions.

## Resources of a reader

Expressions can be deeply nested, so a recursive reader needs a large stack or
its own one. Macros can make a short line stand for a very long expression.
Whoever reads files from unknown sources needs a limit on time and memory.

The term references `*` and `%n` can share subterms. The unfolded
tree can be exponentially larger than the graph, so a checker can save
work by storing equal terms once and reusing results for shared subterms.

Recall searches the last N recorded results and the numbered theorems.
An index can speed up exact-key lookup. The optimizing writer in
`holtrace-opt` uses N = `10000` in base 32, or 1,048,576.
