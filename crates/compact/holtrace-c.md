# HOLTrace-c: an experimental compact format for HOL Light proof traces

**NOTE:** Experimental software. Code, documentation and specifications need further review and may have bugs.

A HOLTrace-c file records HOL Light proofs, with the types, terms, axioms and
definitions that they use. HOLTrace-c nests proof steps that HOLTrace 1
records separately and lets the checker infer some arguments during replay.
This document specifies the format, for authors of
tools that read or write such files. It assumes familiarity with HOL Light's
terms, sequents and ten primitive rules.

`holtrace-opt compact` converts a recorded ordinary trace. `validate` checks
compact records directly, and `expand` writes the primitive inferences as
HOLTrace 1. Keep the original trace because the experimental format may change.

HOLTrace-c was developed for `holtrace-opt` and builds on Daniel J. Bernstein's
HOLTrace format. By convention, file names end with `.5c`.
[HOLTrace](https://holtrace.cr.yp.to/) · [Comparison with HOLTrace 1](https://hol-light-family.github.io/holtrace-opt/holtrace-c-vs-1.html)

## Sample file

This section introduces the format with a small file. The sections after it
specify all lines and symbols.

The file proves the theorem `⊢ T`. HOL Light defines `T` as the equation
`(\p. p) = (\p. p)`. The file declares this equation, defines `T` by it, and
then proves it. The column on the right is not part of the file.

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
:@@%0%1@@%2*\%3%3~1      terms 4 and 5
C5 T                     theorem 0: |- T = ((\p. p) = (\p. p))
=qy-1r                   theorem 1: |- T
/1 Truth                 theorem 1 has the name Truth
```

<a name="types-in-the-sample-file"></a>

### Declaring types

The first character of a line is its kind. `b` declares a type operator applied
to types. `b0 bool` has 0 arguments and declares the type `bool`. `b2 0 1 fun`
has 2 arguments, type 0 and type 1. It declares the function type from `bool` to
`bool->bool`.

Each declaration gets the next number, and later lines refer to it by this
number. Types, terms and theorems are counted separately, so type 1 and term 1
are different objects.

<a name="terms-in-the-sample-file"></a>

### Building terms

`c4 =` declares the constant `=` of type 4, and `d0 p` the variable `p` of type
0, `bool`. Larger terms are written as expressions, after `:`. In an expression,
`%3` stands for term 3, `\` is an abstraction, and `@` applies a function to one
argument. The symbol comes first, and its arguments follow:

| Expression | Term | Reading |
| --- | --- | --- |
| `%3` | `p` | Term 3 |
| `\%3%3` | `\p. p` | Abstraction of the variable `%3`, with the body `%3` |
| `@%2\%3%3` | `(=) (\p. p)` | Term 2, the constant `=`, applied to `\p. p` |
| `@@%2\%3%3\%3%3` | `(\p. p) = (\p. p)` | The same, applied to a second argument |
| `@@%2*\%3%3~1` | `(\p. p) = (\p. p)` | `*` also gives `\p. p` a number, here 4. `~1` is the latest term |
| `@@%0%1@@%2*\%3%3~1` | `T = ((\p. p) = (\p. p))` | `=` for propositions, applied to `T` and to this equation |

The last row is the line `:` of the sample file. `\p. p` gets the number 4, and
the whole term the number 5.

<a name="theorems-in-the-sample-file"></a>

### Defining and proving `T`

`C5 T` defines the constant `T` by term 5. The definition is theorem 0:
`⊢ T = ((\p. p) = (\p. p))`.

The line `=` declares a theorem by its proof. In a proof, `#0` refers to
theorem 0. An inference symbol is followed by its premises.

| Expression | Theorem | Reading |
| --- | --- | --- |
| `#0` | `⊢ T = ((\p. p) = (\p. p))` | Theorem 0 |
| `y#0` | `⊢ ((\p. p) = (\p. p)) = T` | `SYM` of theorem 0 |
| `r%4` | `⊢ (\p. p) = (\p. p)` | `REFL` of term 4, `\p. p` |
| `qy#0r` | `⊢ T` | `EQ_MP` of `y#0` and the same `REFL` |
| `qy-1r` | `⊢ T` | `-1` is the latest theorem, here theorem 0 |

Within `qy#0r`, the symbol `r` has no term. `EQ_MP` needs a proof of
`(\p. p) = (\p. p)`, the left side of its equation, so the reader knows the term
`\p. p` already. The format leaves out such a term: `=qy#0r` proves `⊢ T`. The
knowledge that the reader has at this point is called a [goal](#goals).

`/1 Truth` gives the new theorem, number 1, a name. The named theorems are the
result of the file.

## File structure

A file is a sequence of lines. Each line ends with LF (byte 10), also the last
one. Empty lines are not allowed.

The first line is `HOLTrace-c`, a blank and a number N. N is the number of
recent results that the symbol `.` searches, see [Recall](#recall).

The first character of every other line is its kind:

| Line | Effect |
| --- | --- |
| `a<name>` | Declares a type variable |
| `b<n> <type> .. <type> <name>` | Declares a type operator applied to n types |
| `c<type> <name>` | Declares a constant |
| `d<type> <name>` | Declares a variable |
| `:<expression>` | Declares the term that a term expression describes |
| `X<term>` | Axiom |
| `C<term> <name>` | Definition of a constant |
| `A<type> <term> <theorem> <names>` | Definition of a type |
| `D<n>` | Second theorem of a type definition |
| `=<expression>` | Declares the theorem that a proof expression proves |
| `/<theorem> <name>` | Gives a theorem a name |
| `!<symbols>` | Declares a macro |
| `M#<theorem>` | Declares the implication for modus ponens |
| `N<expression><expression><expression>` | Declares the functions for binary digits |

### Numbers

All numbers are nonnegative integers below 2³², written in base 32 with the
digits `0` to `9` and `A` to `V`. For example:

- `9` means 9, `A` means 10, and `V` means 31.
- `10` means 32, and `VV` means 1023.
- `10000` means 1,048,576.

A number has at least one digit. It ends before the first character that is not
a digit, so `%0%1` needs no separator.

In the lines `a` to `d`, `X`, `C`, `A`, `D` and `/`, a single blank after a
number belongs to the number and is skipped. A writer puts it there if
another number or a name follows. The other lines contain no blanks.

### Names

Name fields follow ordinary HOLTrace. A name at the end of a line contains one
or more printable ASCII bytes (32 to 126), including blanks. In `d0 x`, the
blank belongs to the number and the name is `x`.

### Counters

Types, terms, theorems, type definitions and macros each have a counter that
starts at 0. A declaration gets the present value of its counter, which then
increases by 1. The first line `b0 bool` declares type 0, and the first line
that declares a term declares term 0, whatever stands between them. Inside
expressions, `*` also declares a term or theorem.

A reference names a declaration that comes before it. Two declarations may
declare the same object. They get different numbers, but the objects are
equal.

## Declaration lines

At the start, the type operators `bool` and `ind` without arguments and `fun`
with two arguments exist, and the constants `=` of type `A->A->bool` and `@` of
type `(A->bool)->A`. They still need lines `b` and `c` to get numbers.

### Types, constants and variables

- `a` *name*: The type variable *name*. For example, `aA` declares the type
  variable `A`.
- `b` *n* *type* .. *type* *name*: The type operator *name* applied to the *n*
  types. The operator is required to exist and to have *n* arguments. For
  example, if type 0 is `bool`, `b2 0 0 fun` declares the type `bool->bool`.
- `c` *type* *name*: The constant *name* of the given type. The constant is
  required to exist, and the type to be an instance of its general type. For
  example, if type 2 is `bool->bool->bool`, `c2 =` declares equality of
  propositions.
- `d` *type* *name*: The variable *name* of the given type. For example, if type
  0 is `bool`, `d0 p` declares the variable `p` of type `bool`. Variables with
  the same name and different types are different.
- `:` *T*: The term that the [term expression](#term-expressions) *T* describes.
  For example, `:@%0%1` declares term 0 applied to term 1.

### Axioms and definitions

These lines declare a term or type as part of the theory, and a theorem about
it. Their arguments are numbers of types, terms and theorems.

- `X` *term*: HOL Light's `new_axiom`. The term p is required to have type
  `bool`. This declares the theorem `⊢ p`.
- `C` *term* *name*: HOL Light's `new_basic_definition`. The term is required to
  have the form `v = t`, where v is a variable called *name*. No constant
  *name* may exist, t must have no free variables, and every type variable in t
  must occur in the type of v. This creates the constant c with this name and
  type, and declares the theorem `⊢ c = t`. For example, if term 5 is
  `T = ((\p. p) = (\p. p))` for a variable `T`, `C5 T` defines the constant `T`.
- `A` *type* *term* *theorem* *names*: HOL Light's `new_basic_type_definition`,
  which defines a type by a nonempty predicate. The term P is required to have
  no free variables. The theorem is required to be `⊢ P w` without hypotheses,
  where w has the given type ty. The *names* have the form
  `]TYPE]ABS]REP]A1]..]An]`: a new type operator, two different new constants,
  and the names of the type variables in P, sorted by bytes.

  With T for the type `TYPE` applied to these variables, this creates
  `ABS : ty->T` and `REP : T->ty`, and declares the theorem
  `⊢ ABS (REP a) = a` for a variable a of type T.

  For example, let type 49 be `A->B->bool`, let term 191 be the set of functions
  that stand for a pair, and let theorem 64 say that this set is not empty. Then
  `A1H 5V 20 ]prod]ABS_prod]REP_prod]A]B]` defines the type `prod` of pairs.
- `D` *n*: The other theorem of type definition *n*: `⊢ P r = (REP (ABS r) = r)`
  for a variable r of type ty. For example, `D0` belongs to the first line `A`.

<a name="theorems-and-names"></a>

### Proof lines and theorem names

- `=` *E*: The theorem that the [proof expression](#proof-expressions) *E*
  proves.
- `/` *theorem* *name*: The theorem gets the name. A theorem may have several
  names, but one name must not stand for two theorems. For example, `/1 Truth`
  gives theorem 1 the name `Truth`.

The named theorems, the axioms and the definitions are the result of a replay.

<a name="declarations-for-other-symbols"></a>

### Macro, implication and numeral declarations

- `!` *symbols*: A [macro](#macros), which can stand for these symbols in later
  expressions.
- `M#` *theorem*: The implication for modus ponens. HOL Light defines `==>`, so
  its kernel has no rule for it. The theorem is required to have the form
  `[p] ⊢ (p OP q) = q` for a constant OP and two different variables p and q of
  type `bool`, with p as the only hypothesis. From then on, *the implication* is
  OP. A reader uses the theorem to derive the rule `MP`: from `G ⊢ a OP b` and
  `H ⊢ a`, conclude `G ∪ H ⊢ b`. The steps are `INST` of the theorem with p := a
  and q := b, `PROVE_HYP` with `H ⊢ a`, and `EQ_MP`. `PROVE_HYP` accepts any
  theorem: with `H ⊢ c` for another c, the result is `G ∪ H ∪ {a} ⊢ b`. A file has at most one line `M`. It precedes
  every step that needs an implication.
- `N` *T* *T* *T*: The functions for binary digits. The three term expressions
  are a function for the digit 0, a function for the digit 1, and the empty
  numeral. In HOL Light these are `BIT0`, `BIT1` and `_0`. A file has at most
  one line `N`, before the first numeral.

<a name="expressions"></a>

## Expression syntax

The lines `:` and `N` contain term expressions, and the line `=` contains a proof
expression. Both consist of symbols. A symbol is a single character, followed by
its number if it has one, and then by its arguments, which are expressions
themselves. The number of arguments is known for each symbol, so an expression
needs no brackets. For example, `er%4#0` has this structure:

```text
e          MK_COMB, with two proofs as arguments
  r        first argument: REFL, with one term as argument
    %4     term 4 of the sample file: \p. p
  #0       second argument: theorem 0, |- T = ((\p. p) = (\p. p))
```

The reader evaluates an expression from left to right, and each part before the
next one. The order matters, because `*` gives out numbers, and `.` finds recent
results.

### Symbols in expressions

The tables list all symbols. *E*, *A*, *B*, *C*, *D* and *L* stand for proof
expressions, *T* and *v* for term expressions, and *Y* for a type. A symbol with
an entry in the column "Number" always has a number, and the other symbols never
have one.

[Term expressions](#term-expressions) describe terms:

| Symbol | Number | Arguments | Result |
| --- | --- | --- | --- |
| `%` | Term | | This term |
| `~` | Places back | | A recent term |
| `@` | | *T* *T* | Application |
| `\` | | *v* *T* | Abstraction |
| `*` | | *T* | The same term, with a number for later references |
| `X` | Value | | Numeral |
| `Y` | Value of 30 digits | *T* | Numeral with 30 more digits |
| `$` | Position | | Assumption in scope |

[Proof expressions](#proof-expressions) describe theorems:

| Symbol | Number | Arguments | Result |
| --- | --- | --- | --- |
| `#` | Theorem | | This theorem |
| `-` | Places back | | A recent theorem |
| `.` | | | An earlier theorem, found by its conclusion |
| `*` | | *E* | The same theorem, with a number for later references |
| `_` | | *E* | The same theorem, evaluated without a goal |
| `r` | | *T* | `REFL` |
| `u` | | *T* | `ASSUME` |
| `b` | | *T* | Beta conversion |
| `e` | | *A* *B* | `MK_COMB` |
| `f` | | *v* *E* | `ABS` |
| `v` | | *A* *B* | `TRANS` |
| `w` | | *B* *A* | `TRANS`, second premise first |
| `p` | | *B* *A* | `EQ_MP`, equation last |
| `q` | | *A* *B* | `EQ_MP`, equation first |
| `z` | | *A* *B* | `DEDUCT_ANTISYM_RULE` |
| `s`, `o` | Number of pairs | *E*, then *v* *T* for each pair | `INST` |
| `t` | Number of pairs | *E*, then *Y* *Y* for each pair | `INST_TYPE` |
| `y` | | *E* | `SYM` |
| `x` | | *C* *D* *E* | Equation between the other sides of *C* and *E* |
| `h` | | *A* *B* | `PROVE_HYP` |
| `g` | | *B* `$`*n* *A* | `PROVE_HYP` for hypothesis *n* of *B* |
| `m`, `n` | | *A* *B* | Modus ponens |
| `a` | Number of premises | *E*, then the premises | Repeated modus ponens |
| `i`, `j`, `{`, `}` | Number of premises | *L*, the premises, then terms | Use of the theorem *L* as a rule |
| `k`, `l`, `[`, `]` | Number of premises | *L*, terms, then the premises | Use of the theorem *L* as a rule |
| `;` | | One of the eight symbols above, with its number and arguments | The same use, also entered in the rule table |
| `,` | | The premises and terms | Use of a rule from the table |

`&` stands for a type. `!` and `?` occur in both kinds of expressions:

| Symbol | Number | Arguments | Result |
| --- | --- | --- | --- |
| `&` | Type | | This type, as the argument *Y* of `t` |
| `!` | Macro | One for each `?` in the macro | The symbols of the [macro](#macros) |
| `?` | | | In the body of a macro: an argument of the call |

Directly after `=`, all arguments are written. Within another expression, the
reader can often derive a term from its surroundings. This term is then left
out, and the order of premises can change, as [Goals](#goals) describes.

<a name="declarations-for-the-examples"></a>

### Type, term and macro declarations for the examples

The examples below refer to types, terms and theorems by number. They assume that
a file has the lines of the [sample file](#sample-file), followed by these lines.
Each one is a declaration as in [Declaration lines](#declaration-lines), and not
an expression:

```text
c0 T                     term 6: the constant T of type bool
aA                       type 5: the type variable A
d5 x                     term 7: the variable x of type A
d0 y                     term 8: the variable y of type bool
!q#0?                    macro 0
```

Together, the lines declare these objects:

| Reference | Object |
| --- | --- |
| `&0` | The type `bool` |
| `&5` | The type variable `A` |
| `%0` | The constant `=` for the type `bool` |
| `%2` | The constant `=` for the type `bool->bool` |
| `%3` | The variable `p` of type `bool` |
| `%4` | The term `\p. p` |
| `%6` | The constant `T` |
| `%7` | The variable `x` of type `A` |
| `%8` | The variable `y` of type `bool` |
| `#0` | The theorem `⊢ T = ((\p. p) = (\p. p))` |
| `#1` | The theorem `⊢ T` |
| `!0` | The macro with the body `q#0?` |

## Term expressions

Each entry gives a symbol with its number and arguments. *T* stands for a term
expression.

- `%` *n*: Term *n*. For example, `%3` is `p`.
- `~` *n*: The term *n* places back. `~1` is the latest term. After the
  declarations above, `~1` is `y`, and `~3` is the constant `T`.
- `@` *T* *T*: Application of the first term to the second. The types are
  required to fit. For example, `@@%0%3%3` is `p = p`, the application of `=` to
  two arguments.
- `\` *T* *T*: Abstraction. The first term is required to be a variable. For
  example, `\%3%3` is `\p. p`.
- `*` *T*: The term *T*, which also gets the next number. The number is given
  after *T* is complete, so inner terms come first. It counts for all later
  references, also in the same line. For example, `@@%2*\%3%3~1` is
  `(\p. p) = (\p. p)`, and `\p. p` has a number from then on.
- `X` *n*: The numeral *n*. The reader writes *n* in binary and applies a digit
  function for each digit, with the lowest digit outermost. For example, `X6` is
  `BIT0 (BIT1 (BIT1 _0))`, and `X0` is `_0`.
- `Y` *n* *T*: The 30 binary digits of *n* in front of the numeral *T*, as its
  lowest digits. *n* is required to be below 2³⁰. This always applies 30
  functions, also for leading zeros. For example, `Y3X1` is a numeral for
  2³⁰ + 3.
- `$` *n*: An assumption, see [Assumptions in scope](#assumptions-in-scope).
  For example, in `=h#1u$0`, `$0` is the conclusion of theorem 1, `T`.

A type inside an expression is `&` *n*: type *n*.

## Proof expressions

Each entry gives a symbol with its number and **all its arguments**, as directly
after `=`. *E*, *A* and *B* stand for proof expressions, *T* and *v* for term
expressions, and *Y* for a type. The examples are complete lines. They use the
[declarations above](#declarations-for-the-examples).

<a name="existing-theorems"></a>

### Theorem references, numbering and goal reset

- `#` *n*: Theorem *n*. For example, `=#1` proves `⊢ T`.
- `-` *n*: The theorem *n* places back. `-1` is the latest theorem. For example,
  `=-2` proves `⊢ T = ((\p. p) = (\p. p))`, because theorem 1 is the latest one.
- `.`: An earlier theorem that the goal identifies, see [Recall](#recall). For
  example, `=q#0.` proves `⊢ (\p. p) = (\p. p)`. Theorem 0 is an equation with
  the left side `T`, and `.` finds theorem 1.
- `*` *E*: The theorem that *E* proves, which also gets the next theorem number.
  For example, `=y*y#0` declares two theorems: first the one of `y#0`, then the
  one of the whole line.
- `_` *E*: The theorem that *E* proves, evaluated without a goal. All arguments
  of the first symbol in *E* are then written. For example, `=v#0_r@@%2%4%4`
  proves `⊢ T = ((\p. p) = (\p. p))`. Without `_`, the same step is `=v#0r`.

### Primitive rules

"The same" means the same up to the names of bound variables. A *merged* set of
hypotheses contains those of both premises.

- `r` *T*: HOL Light's `REFL`. This concludes `⊢ T = T`.
  For example, term 4 is `\p. p`, so `=r%4` proves `⊢ (\p. p) = (\p. p)`.
- `u` *T*: HOL Light's `ASSUME`. The term is required to have type `bool`. This
  concludes `T ⊢ T`. For example, term 3 is `p`, so `=u%3` proves `p ⊢ p`.
- `b` *T*: Beta conversion. The term is required to have the form `(\v. s) x`.
  This concludes `⊢ (\v. s) x = s[x/v]`. For example, `@%4%6` is term 4
  applied to term 6, `(\p. p) T`, and `=b@%4%6` proves `⊢ (\p. p) T = T`.

  HOL Light's `BETA` accepts only `x = v`. The reader proves this case,
  `(\v. s) v = s`, and instantiates v with x. If x is v, it leaves out the
  instantiation.
- `e` *A* *B*: HOL Light's `MK_COMB`. *A* and *B* are required to prove `f = g`
  and `x = y`, where f can be applied to x. This concludes `f x = g y` from the
  merged hypotheses. For example, `=er%4#0` proves
  `⊢ (\p. p) T = (\p. p) ((\p. p) = (\p. p))`. The premises are `r%4`, which
  proves `⊢ (\p. p) = (\p. p)`, and theorem 0, `⊢ T = ((\p. p) = (\p. p))`.
- `f` *v* *E*: HOL Light's `ABS`. *E* is required to prove `s = t`, and *v* to be
  a variable that is not free in a hypothesis. This concludes
  `(\v. s) = (\v. t)` from the same hypotheses. For example, `=f%3r%3` proves
  `⊢ (\p. p) = (\p. p)`. The variable is term 3, `p`, and the premise `r%3`
  proves `⊢ p = p`.
- `v` *A* *B*: HOL Light's `TRANS`. *A* and *B* are required to prove `s = m` and
  `n = t`, where m and n are the same. This concludes `s = t` from the merged
  hypotheses. For example, `=v#0y#0` proves `⊢ T = T`. The premises are
  theorem 0, `⊢ T = ((\p. p) = (\p. p))`, and the same equation with its sides
  exchanged by `y`.
- `w` *B* *A*: The same rule with the premises in the other order: first `n = t`,
  then `s = m`. For example, `=wy#0#0` proves `⊢ T = T` from the same two
  premises.
- `p` *B* *A*: HOL Light's `EQ_MP`. *B* and *A* are required to prove `m` and
  `n = t`, where m and n are the same. This concludes `t` from the merged
  hypotheses. For example, `=p#1#0` proves `⊢ (\p. p) = (\p. p)`.
  Theorem 1 is `⊢ T`, and theorem 0 is `⊢ T = ((\p. p) = (\p. p))`.
- `q` *A* *B*: The same rule with the equation first. For example, `=q#0#1`
  proves `⊢ (\p. p) = (\p. p)` from the same two premises.
- `z` *A* *B*: HOL Light's `DEDUCT_ANTISYM_RULE`. If *A* proves `G ⊢ a` and *B*
  proves `H ⊢ b`, this concludes `a = b`. The hypotheses are those of G without
  b, and those of H without a. For example, `=zu%3#1` proves `p ⊢ p = T`. The
  premises are `u%3`, which proves `p ⊢ p`, and theorem 1, `⊢ T`.
- `s` *n* *E* *v* *T* .. *v* *T*: HOL Light's `INST`, with *n* pairs of a
  variable and its replacement, which are required to have the same type. This
  replaces the variables in the hypotheses and in the conclusion of *E*. For
  example, `=s1u%3%3%6` proves `T ⊢ T`. `s1` has one pair, `u%3` proves `p ⊢ p`,
  and the pair is `%3%6`: it replaces term 3, `p`, by term 6, `T`.

  If a variable occurs in several pairs, the first one counts, and the others
  have no effect.
- `o` *n* *E* *v* *T* .. *v* *T*: The same, but later pairs for a variable can
  affect the names of bound variables, as in HOLTrace 1. The two differ only if
  a variable occurs twice. For example, take `\y. y = p` and the pairs
  `p := T, p := y`. With `s`, `=s2r\%8@@%0%8%3%3%6%3%8` proves
  `⊢ (\y. y = T) = (\y. y = T)`. With `o`, `=o2r\%8@@%0%8%3%3%6%3%8` proves
  `⊢ (\y'. y' = T) = (\y'. y' = T)`, because the second pair mentions `y`.
- `t` *n* *E* *Y* *Y* .. *Y* *Y*: HOL Light's `INST_TYPE`, with *n* pairs of a
  type variable and its replacement. The first pair for a type variable counts.
  For example, `=t1r%7&5&0` proves `⊢ x = x` for a variable `x` of type `bool`.
  `t1` has one pair, and `r%7` proves `⊢ x = x` for term 7, `x` of type `A`. The
  pair is `&5&0`: it replaces type 5, `A`, by type 0, `bool`.

### Derived rules

These symbols stand for a few primitive steps. The reader may take any steps
that give the same conclusion, with the same bound names, and the same
hypotheses.

- `y` *E*: `SYM`. *E* is required to prove `s = t`. This concludes `t = s`. For
  example, theorem 0 is `⊢ T = ((\p. p) = (\p. p))`, so `=y#0` proves
  `⊢ ((\p. p) = (\p. p)) = T`.
- `x` *C* *D* *E*: Turns an equation over at both ends. The three proof
  expressions are required to prove `a = b`, `a = r` and `r = s`. This concludes
  `b = s`. For example, `=x#0#0y#0` proves
  `⊢ ((\p. p) = (\p. p)) = T`. Here a and s are `T`, and b and r are
  `(\p. p) = (\p. p)`.
- `h` *A* *B*: `PROVE_HYP`. If *A* proves `G ⊢ a` and *B* proves `H ⊢ b`, this
  concludes `b`. The hypotheses are G, and those of H without a. If a is no
  hypothesis of *B*, the hypotheses G are added all the same. For example,
  `=h#1u%6` proves `⊢ T`. *A* is theorem 1, `⊢ T`, and *B* is `u%6`, which proves
  `T ⊢ T`.
- `g` *B* `$` *n* *A*: The same rule with *B* first. *A* proves hypothesis *n* of
  *B*, counted from 0 in the [order of hypotheses](#order-of-hypotheses). Here
  `$` *n* is a number and no term. For example, `=gu%6$0#1` proves `⊢ T`.
  *B* is `u%6`, which proves `T ⊢ T`, `$0` selects its only hypothesis, and *A* is
  theorem 1.
- `m` *A* *B*: Modus ponens, with the implication OP that `M` declares. *B* is
  required to prove `a OP b`, and *A* should prove `a`. This concludes `b` from the
  merged hypotheses. If *A* proves something else, `a` stays as a hypothesis.
  For example, if theorem 5 is `⊢ a ==> b` and theorem 6 is `⊢ a`, `=m#6#5`
  concludes `⊢ b`.
- `n` *A* *B*: The same rule. It differs from `m` only within other expressions,
  see [Goals](#goals). For example, `=n#6#5` has the same result as `=m#6#5`.
- `a` *n* *E* *A* .. *A*: Modus ponens with *n* premises, one after the other.
  *E* is required to prove `a1 OP a2 OP .. b`, and the *A* to prove a1, a2 and so
  on. For example, if theorem 5 is `⊢ a ==> b ==> c`, `a2#5#6#7` proves c from
  theorems 6 and 7, which prove a and b.

<a name="uses-of-a-theorem-as-a-rule"></a>

### Lemma application symbols

These symbols replace the variables of a theorem *L* and remove its hypotheses
or the left side of its equation with premises. The examples show complete
lines, and [Theorems as rules](#theorems-as-rules) gives the exact rules. In most
examples, *L* is `zu%3#1`, which proves `p ⊢ p = T`.

- `i` *n* *L* *E* .. *E* *T* .. *T*: The hypotheses of *L* are premises. For
  example, `=i1zu%3#1#1` proves `⊢ T = T`. The premise `#1` proves `T`, so `p`
  is `T`.
- `k` *n* *L* *T* .. *T* *E* .. *E*: The same, with the terms for variables before
  the premises. For example, `=k1zu%3#1%6#1` proves `⊢ T = T`. `%6` is the term
  for `p`.
- `j` *n* *L* *E* .. *E* *T* .. *T*: The hypotheses of *L* stay. Premises are the
  antecedents of implications. For example, `=j0r%3%6` proves `⊢ T = T`: it has no
  premise and replaces `p` by `T` in `⊢ p = p`.
- `l` *n* *L* *T* .. *T* *E* .. *E*: The same, with the terms first. For example,
  `=l0r%3%6` proves `⊢ T = T`.
- `{` *n* *L* *E* .. *E* *T* .. *T*: Like `i`, and the left side of the equation
  that *L* concludes is the last premise. For example, `={2zu%3#1#1#1` proves
  `⊢ T`. The first premise is for the hypothesis `p`, and the second one for the
  left side `p`.
- `[` *n* *L* *T* .. *T* *E* .. *E*: The same, with the terms first. For example,
  `=[2zu%3#1%6#1#1` proves `⊢ T`.
- `}` *n* *L* *E* .. *E* *T* .. *T*: Like `j`, and the left side of the equation
  that *L* concludes is the last premise. For example, `=}1#0#1` proves
  `⊢ (\p. p) = (\p. p)`. Theorem 0 has no variables, and its left side is `T`.
- `]` *n* *L* *T* .. *T* *E* .. *E*: The same, with the terms first. For example,
  `=]1zu%3#1%6#1` proves `T ⊢ T`. The hypothesis of *L* stays.
- `;` in front of one of these symbols: The same use, which also enters *L* in
  the [rule table](#rule-table). For example, `=vy#0;j0r%3` proves
  `⊢ ((\p. p) = (\p. p)) = T`. The second premise of `v` has the left side `T`, so
  `p` is `T`, and no term follows.
- `,`: A use of a rule from the table. For example, `=vvy#0;j0r%3,` proves
  `⊢ ((\p. p) = (\p. p)) = T`. The `,` stands for another `j0r%3`.

### Macro calls

- `!` *n*: The symbols of macro *n*. For example, `=!0#1` proves
  `⊢ (\p. p) = (\p. p)`, because macro 0 turns it into `=q#0#1`.
- `?`: An argument of the call. It occurs only in the body of a
  [macro](#macros). In `=!0#1`, the argument `#1` takes the place of `?` in
  `q#0?`.

### Assumptions in scope

`$n` in a term expression is a term that the surrounding rules supply, so that
`ASSUME` of a large statement does not have to write it. The reader keeps these
terms on a stack, and `$0` is the innermost one.

- `h`: while *B* is evaluated, the conclusion of *A* is on the stack.
- `z`: while *B* is evaluated, the conclusion of *A* is on the stack. If the goal
  is *whole l = r*, r is on the stack while *A* is evaluated.

For example, in `=h#1u$0`, the conclusion of `#1` is `T`, so `u$0` means `u%6`.
The line `=h#1u$0` proves `⊢ T`.

The evaluation of a lemma or a premise inside *A* or *B* sees the same stack. At
the start of a line, the stack is empty.

## Goals

Before the reader evaluates a part of an expression, it often knows something
about the result. For example, after the first premise of `TRANS` has given
`⊢ s = m`, the left side of the second premise has to be m. In `=v#0r`, `r`
therefore stands for `REFL` of the right side of theorem 0, and no term follows
it: `=v#0r` proves `⊢ T = ((\p. p) = (\p. p))`.

This knowledge is the *goal* of the part:

| Goal | Knowledge about the theorem |
| --- | --- |
| *none* | Nothing |
| *left t* | The conclusion is an equation with the left side t |
| *right t* | The conclusion is an equation with the right side t |
| *whole t* | The conclusion is t |
| *shape t* | The conclusion is t, except for names of bound variables |

The expression after `=` has the goal *none*. For all other parts, the tables
below give the goal. The goal decides which arguments are written, so a writer
has no choice: an argument that the goal determines must be left out.

Except in *shape*, the term t has the bound names of the theorem. *shape*
arises only from hypotheses, because kernels may forget the bound names there.
Only `.` uses such a goal, and `*`, macros and `u` as a premise pass it on.
**Every other symbol treats *shape* as *none*.**

A goal is a hint. The reader does not compare the result with it. If the
result is another theorem, a later rule usually fails. If none does, the file
proves something else than its author wanted.

### Terms determined by goals

*Equation* means the constant `=` applied to two terms.

| Symbol | Goal | Term |
| --- | --- | --- |
| `r` | *left t*, *right t* | Left out: t |
| | *whole l = r* | Left out: l |
| | *none* | Written |
| `u` | *whole t* | Left out: t |
| | any other | Written |
| `b` | *left t* | Left out: t |
| | *whole l = r* | Left out: l |
| | *none*, *right t* | Written |

<a name="goals-of-premises"></a>

### Premise goals

The table gives the arguments in the order in which they stand in the file, each
with its goal. m always stands for the middle term, taken from the premise that
has just been proved. For `v`, `w`, `p` and `q`, A is the first premise of the
HOL Light rule and B the second one: `TRANS A B` and `EQ_MP A B`.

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

The remaining premises and symbols have these goals:

- `s`, `o` and `t`: *none* for the theorem.
- `y`: *left t*, *right t* and *whole l = r* become *right t*, *left t* and
  *whole r = l*.
- `*` passes its goal on, and `_` replaces it by *none*.

For `x`, the arguments are called C: `⊢ a = b`, D: `⊢ a = r` and E: `⊢ r = s`:

| Goal | Arguments with their goals |
| --- | --- |
| *left b* | C: *right b*, then D: *left a*, then E: *left r* |
| *whole b = s* | C: *right b*, then D: *left a*, then E: *whole r = s* |
| *right s* | E: *right s*, then D: *right r*, then C: *left a* |
| *none* | C: *none*, then D: *left a*, then E: *left r* |

After the first theorem, a is the left side of C (or of D for *right s*), and r
is the right side of D (or the left side of E for *right s*).

The other derived rules have these goals:

| Symbol | Arguments with their goals |
| --- | --- |
| `h` | A: *none*, then B: the goal of `h` |
| `g` | B: the goal of `g`, then `$n`, then A: *whole t* if hypothesis t contains no abstraction, and *shape t* if it does |
| `m` | A: *none*, then B: *none* |
| `n` | A: *none*, giving `⊢ a`; then B: *whole a OP t* if the goal is *whole t*, else *none* |
| `a<n>` | E: *none*. Then n times: from `⊢ p OP q`, the argument for p with goal *whole p*, and MP |

## Recall

`.` finds an earlier theorem by its conclusion, so that no number is needed. For
example, in `=q#0.`, the equation is `T = ((\p. p) = (\p. p))`. The other premise
has to be `T`, and `.` finds theorem 1. The line `=q#0.` proves
`⊢ (\p. p) = (\p. p)`, like `=q#0#1`.

The *keys* of a theorem are both sides of its conclusion if this is an
equation, and otherwise the whole conclusion. A left side, a right side and a
whole statement are different kinds of keys.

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

A theorem can be used as a rule, called a *lemma* here. For example, theorem 0,
`⊢ T = ((\p. p) = (\p. p))`, turns a proof of `T` into one of its right side:
`=}1#0#1` proves `⊢ (\p. p) = (\p. p)`. In `}1#0#1`, the number 1 counts the
premises, `#0` is the lemma, and `#1` its premise.

`i<n>` and seven related symbols use a lemma L with n premises. The reader finds
the variables of L by matching and removes the premises by cuts.

For example, let L be the theorem

```text
|- m <= n ==> n <= p ==> m <= p
```

Then `j2LAB` with the goal *whole a <= b* is a use of L with two premises. The
goal gives m and p. The premise A has the goal *none*, because n is not known
yet. If it proves `⊢ a <= c`, then n is c, and B has the goal *whole c <= b*.

<a name="symbols-for-lemmas"></a>

### Lemma forms and argument order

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

<a name="evaluation-of-a-use"></a>

### Lemma matching and instantiation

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

A macro stands for a piece of an expression that occurs often. For example,
macro 0 above has the body `q#0?`, and `?` stands for an argument. So `=!0#1`
means `=q#0#1`, and `=!0#1` proves `⊢ (\p. p) = (\p. p)`.

`!B` declares a macro. B is a sequence of symbols, each with its number if it
has one. It does not have to be a complete expression. In any expression, `!n`
stands for the body of macro n.

`?` in a body stands for an argument. The arguments follow the call, in the
order of the `?` in the body. For example, if macro 1 has the body `py?#7`,
`!1E` stands for `pyE#7`.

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

<a name="a-proof-using-lemmas"></a>

## Nested lemma applications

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

<a name="trusted-parts"></a>

## Trust assumptions

With a sound kernel, the replayed inferences establish that the named
sequents follow from the recorded axioms and definitions. Compare those
sequents and declarations with the intended ones before relying on the
result.

An expander can instead produce ordinary instructions for an independent
checker to replay. The proof check takes place when that checker runs the
instructions.

<a name="resources-of-a-reader"></a>

## Replay time and memory

Expressions can be deeply nested, so a recursive reader needs a large stack or
its own one. Macros can make a short line stand for a very long expression.
Whoever reads files from unknown sources needs a limit on time and memory.

The term references `*` and `%n` can share subterms. The unfolded
tree can be exponentially larger than the graph, so a checker can save
work by storing equal terms once and reusing results for shared subterms.

Recall searches the last N recorded results and the numbered theorems.
An index can speed up exact-key lookup. The optimizing writer in
`holtrace-opt` uses N = `10000` in base 32, or 1,048,576.
