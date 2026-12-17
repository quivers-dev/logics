---
title: "Dynamic predicate logic"
description: "Formulas as relations between assignments, letting an indefinite bind a later pronoun, with entailment as consequence over finite models."
---

In *a man walks in the park; he whistles*, the pronoun in the second sentence depends on the indefinite in the first,
though in first-order logic the quantifier of a translation of the first sentence cannot bind a variable of the second.
In dynamic predicate logic ([Groenendijk and Stokhof, 1991](https://doi.org/10.1007/BF00628304)) a formula denotes a
relation between assignments, the inputs from which it can be processed and the outputs it produces, and an
existential quantifier sets a variable in its outputs, which a later formula can read.

This module defines the formulas and finite models of dynamic predicate logic and its notion of entailment. The logic
has models and no decision procedure, so its entailment is consequence over a given finite class of models,
built by `logic.Consequence`. It is not reflexive, monotone, or transitive, which the tests below exhibit.

## Formulas and models

The formulas are those of first-order logic without function symbols:

$$
A, B ::= P(x_1, \dots, x_n) \mid \neg A \mid A \wedge B \mid A \vee B \mid A \rightarrow B \mid \exists x\, A \mid \forall x\, A.
$$

A model has a domain $\{0, \dots, n - 1\}$ and lists, for each predicate it interprets, the tuples the predicate holds
of. A formula with a predicate the model does not list, or one whose tuples differ in length from its arguments, has
no value in the model. An assignment maps the variables of a judgment to entities.

```qvr
import std.data as D
import logic as L

export family Formula : Type
    constructor Pred : String * D.List[String] -> Formula
    constructor Not : Formula -> Formula
    constructor And : Formula * Formula -> Formula
    constructor Or : Formula * Formula -> Formula
    constructor Implies : Formula * Formula -> Formula
    constructor Exists : String * Formula -> Formula
    constructor Forall : String * Formula -> Formula

#! A domain {0, ..., size - 1} and the tuples each listed predicate holds of.
export family Structure : Type
    constructor Domain : Int * D.List[String * D.List[D.List[Int]]] -> Structure

#! Entities for the variables of a judgment.
export family Assignment : Type
    constructor Assigned : D.List[String * Int] -> Assignment

#! Why a formula has no value in a model.
export family Problem : Type deriving (Eq, Show)
    constructor Uninterpreted : String -> Problem
    constructor WrongArity : String * Int -> Problem
```

Structural equality is not derived for a family with list fields, so `formula_eq` is written out.

```qvr
define same_names(xs : D.List[String], ys : D.List[String]) : Bool !{} =
    case (xs, ys)
        (D.Nil, D.Nil) =>
            return true
        (D.Cons(x, r), D.Cons(y, t)) =>
            if x == y then
                same_names(r, t)
            else
                return false
        _ =>
            return false

#! Syntactic equality of formulas.
export define formula_eq(a : Formula, b : Formula) : Bool !{} =
    case (a, b)
        (Pred(p, xs), Pred(q, ys)) =>
            let args <- same_names(xs, ys)
            return p == q && args
        (Not(x), Not(y)) =>
            formula_eq(x, y)
        (And(x, y), And(z, w)) =>
            let l <- formula_eq(x, z)
            let r <- formula_eq(y, w)
            return l && r
        (Or(x, y), Or(z, w)) =>
            let l <- formula_eq(x, z)
            let r <- formula_eq(y, w)
            return l && r
        (Implies(x, y), Implies(z, w)) =>
            let l <- formula_eq(x, z)
            let r <- formula_eq(y, w)
            return l && r
        (Exists(v, x), Exists(u, y)) =>
            let body <- formula_eq(x, y)
            return v == u && body
        (Forall(v, x), Forall(u, y)) =>
            let body <- formula_eq(x, y)
            return v == u && body
        _ =>
            return false
```

`interpreted(m, a)` returns the first predicate of $a$ that $m$ does not interpret at the arity $a$ uses, if any. The
semantics below is computed only for formulas that pass this check, so that a predicate's tuples are always listed.

```qvr
define extension(preds : D.List[String * D.List[D.List[Int]]], name : String) : D.Option[D.List[D.List[Int]]] !{} =
    case preds
        D.Nil =>
            return D.None
        D.Cons((p, ts), rest) =>
            if p == name then
                return D.Some(ts)
            else
                extension(rest, name)

define all_of_length(ts : D.List[D.List[Int]], n : Int) : Bool !{} =
    case ts
        D.Nil =>
            return true
        D.Cons(t, rest) =>
            let k <- D.length[Int](t)
            if k == n then
                all_of_length(rest, n)
            else
                return false

#! The first predicate of `a` that `m` does not interpret at its arity.
export define interpreted(m : Structure, a : Formula) : D.Option[Problem] !{} =
    let Domain(_, preds) = m
    case a
        Pred(name, args) =>
            let found <- extension(preds, name)
            let n <- D.length[String](args)
            case found
                D.None =>
                    return D.Some(Uninterpreted(name))
                D.Some(ts) =>
                    let fits <- all_of_length(ts, n)
                    if fits then
                        return D.None
                    else
                        return D.Some(WrongArity(name, n))
        Not(x) =>
            interpreted(m, x)
        And(x, y) =>
            both(x, y)
        Or(x, y) =>
            both(x, y)
        Implies(x, y) =>
            both(x, y)
        Exists(_, x) =>
            interpreted(m, x)
        Forall(_, x) =>
            interpreted(m, x)
where
    define both(x : Formula, y : Formula) : D.Option[Problem] !{} =
        let left <- interpreted(m, x)
        case left
            D.Some(_) =>
                return left
            D.None =>
                interpreted(m, y)

define all_interpreted(m : Structure, xs : D.List[Formula]) : D.Option[Problem] !{} =
    case xs
        D.Nil =>
            return D.None
        D.Cons(a, rest) =>
            let found <- interpreted(m, a)
            case found
                D.Some(_) =>
                    return found
                D.None =>
                    all_interpreted(m, rest)
```

## Relations between assignments

Write $g[x]h$ when $h$ differs from $g$ at most in the value of $x$. The relation $[\![A]\!]$ that a formula denotes is
defined by recursion on $A$:

$$
\begin{aligned}
[\![P(x_1, \dots, x_n)]\!] &= \{(g, g) : (g(x_1), \dots, g(x_n)) \in I(P)\}, &
[\![\neg A]\!] &= \{(g, g) : \neg\exists h\, (g, h) \in [\![A]\!]\}, \\
[\![A \wedge B]\!] &= [\![A]\!] \mathbin{;} [\![B]\!], &
[\![\exists x\, A]\!] &= \{(g, h) : \exists k\, (g[x]k \wedge (k, h) \in [\![A]\!])\}, \\
[\![A \vee B]\!] &= \{(g, g) : \exists h\, (g, h) \in [\![A]\!] \cup [\![B]\!]\}, &
[\![A \rightarrow B]\!] &= \{(g, g) : \forall h\, ((g, h) \in [\![A]\!] \Rightarrow \exists k\, (h, k) \in [\![B]\!])\}, \\
[\![\forall x\, A]\!] &= \{(g, g) : \forall k\, (g[x]k \Rightarrow \exists h\, (k, h) \in [\![A]\!])\}, &&
\end{aligned}
$$

where $;$ is relational composition. Conjunction and the existential quantifier pass on their outputs. The others are
*tests*: they relate an input only to itself. `outputs(m, a, g)` lists the $h$ with $(g, h) \in [\![A]\!]$, by
recursion on $A$ and on the finite domain.

```qvr
define get(entries : D.List[String * Int], x : String) : D.Option[Int] !{} =
    case entries
        D.Nil =>
            return D.None
        D.Cons((y, d), rest) =>
            if y == x then
                return D.Some(d)
            else
                get(rest, x)

define set(entries : D.List[String * Int], x : String, d : Int) : D.List[String * Int] !{} =
    case entries
        D.Nil =>
            return D.Cons((x, d), D.Nil)
        D.Cons((y, e), rest) =>
            if y == x then
                return D.Cons((x, d), rest)
            else
                let more <- set(rest, x, d)
                return D.Cons((y, e), more)

define read_all(entries : D.List[String * Int], xs : D.List[String]) : D.Option[D.List[Int]] !{} =
    case xs
        D.Nil =>
            return D.Some(D.Nil)
        D.Cons(x, rest) =>
            let here <- get(entries, x)
            let more <- read_all(entries, rest)
            case (here, more)
                (D.Some(d), D.Some(ds)) =>
                    return D.Some(D.Cons(d, ds))
                _ =>
                    return D.None

define same_ints(xs : D.List[Int], ys : D.List[Int]) : Bool !{} =
    case (xs, ys)
        (D.Nil, D.Nil) =>
            return true
        (D.Cons(x, r), D.Cons(y, t)) =>
            if x == y then
                same_ints(r, t)
            else
                return false
        _ =>
            return false

define is_empty(xs : D.List[Assignment]) : Bool !{} =
    case xs
        D.Nil =>
            return true
        _ =>
            return false

# The predicate is interpreted and every argument is assigned: `interpreted`
# and `all_assignments` over the judgment's variables ensure both.
define holds_of(m : Structure, name : String, args : D.List[String], g : Assignment) : Bool !{} =
    let Domain(_, preds) = m
    let Assigned(entries) = g
    let values <- read_all(entries, args)
    let found <- extension(preds, name)
    case (values, found)
        (D.Some(ds), D.Some(ts)) =>
            D.member[D.List[Int]](same_ints, ds, ts)
        _ =>
            return false

define outputs(m : Structure, a : Formula, g : Assignment) : D.List[Assignment] !{} =
    let Domain(size, _) = m
    case a
        Pred(name, args) =>
            let ok <- holds_of(m, name, args, g)
            test_only(ok, g)
        Not(x) =>
            let hs <- outputs(m, x, g)
            let none <- is_empty(hs)
            test_only(none, g)
        And(x, y) =>
            let hs <- outputs(m, x, g)
            continue_all(m, y, hs)
        Or(x, y) =>
            let hs <- outputs(m, x, g)
            let ks <- outputs(m, y, g)
            let left <- is_empty(hs)
            let right <- is_empty(ks)
            test_only(not (left && right), g)
        Implies(x, y) =>
            let hs <- outputs(m, x, g)
            let ok <- every_continues(m, y, hs)
            test_only(ok, g)
        Exists(v, x) =>
            let ks <- resets(g, v, 0, size)
            continue_all(m, x, ks)
        Forall(v, x) =>
            let ks <- resets(g, v, 0, size)
            let ok <- every_continues(m, x, ks)
            test_only(ok, g)
where
    define test_only(ok : Bool, h : Assignment) : D.List[Assignment] !{} =
        if ok then
            return D.Cons(h, D.Nil)
        else
            return D.Nil

define continue_all(m : Structure, a : Formula, inputs : D.List[Assignment]) : D.List[Assignment] !{} =
    case inputs
        D.Nil =>
            return D.Nil
        D.Cons(h, rest) =>
            let here <- outputs(m, a, h)
            let more <- continue_all(m, a, rest)
            D.append[Assignment](here, more)

define every_continues(m : Structure, a : Formula, inputs : D.List[Assignment]) : Bool !{} =
    case inputs
        D.Nil =>
            return true
        D.Cons(h, rest) =>
            let here <- outputs(m, a, h)
            let none <- is_empty(here)
            if none then
                return false
            else
                every_continues(m, a, rest)

define resets(g : Assignment, v : String, d : Int, size : Int) : D.List[Assignment] !{} =
    if d >= size then
        return D.Nil
    else
        let Assigned(entries) = g
        let changed <- set(entries, v, d)
        let more <- resets(g, v, d + 1, size)
        return D.Cons(Assigned(changed), more)
```

## Entailment

A sequence of premises is processed in order, each from the outputs of the last. A judgment $A_1, \dots, A_n \vdash B$
is satisfied in a model when every output of the sequence $A_1 ; \dots ; A_n$ from any assignment to the judgment's
variables is an input from which $B$ has an output:

$$
M \vDash A_1, \dots, A_n \vdash B \iff \forall g, h\, \bigl((g, h) \in [\![A_1]\!] \mathbin{;} \dots \mathbin{;} [\![A_n]\!] \Rightarrow \exists k\, (h, k) \in [\![B]\!]\bigr).
$$

This is the dynamic entailment of Groenendijk and Stokhof (1991). The value of a formula in a model is the relation it
denotes, listed as pairs of assignments to its own variables. A pair appears once for each way of reaching its output, so
the list may repeat a pair, as when two nested quantifiers bind the same variable.

```qvr
define variables(a : Formula, acc : D.List[String]) : D.List[String] !{} =
    case a
        Pred(_, args) =>
            add_all(args, acc)
        Not(x) =>
            variables(x, acc)
        And(x, y) =>
            let l <- variables(x, acc)
            variables(y, l)
        Or(x, y) =>
            let l <- variables(x, acc)
            variables(y, l)
        Implies(x, y) =>
            let l <- variables(x, acc)
            variables(y, l)
        Exists(v, x) =>
            let l <- add_all(D.Cons(v, D.Nil), acc)
            variables(x, l)
        Forall(v, x) =>
            let l <- add_all(D.Cons(v, D.Nil), acc)
            variables(x, l)
where
    define add_all(xs : D.List[String], seen : D.List[String]) : D.List[String] !{} =
        case xs
            D.Nil =>
                return seen
            D.Cons(x, rest) =>
                let present <- D.member[String](D.eq_string, x, seen)
                if present then
                    add_all(rest, seen)
                else
                    add_all(rest, D.Cons(x, seen))

#! Every assignment of entities to the variables.
define all_assignments(xs : D.List[String], size : Int) : D.List[Assignment] !{} =
    case xs
        D.Nil =>
            return D.Cons(Assigned(D.Nil), D.Nil)
        D.Cons(x, rest) =>
            let tails <- all_assignments(rest, size)
            spread(x, 0, size, tails)
where
    define spread(x : String, d : Int, n : Int, tails : D.List[Assignment]) : D.List[Assignment] !{} =
        if d >= n then
            return D.Nil
        else
            let here <- prefix(x, d, tails)
            let more <- spread(x, d + 1, n, tails)
            D.append[Assignment](here, more)
    define prefix(x : String, d : Int, ts : D.List[Assignment]) : D.List[Assignment] !{} =
        case ts
            D.Nil =>
                return D.Nil
            D.Cons(Assigned(entries), more) =>
                let rest <- prefix(x, d, more)
                return D.Cons(Assigned(D.Cons((x, d), entries)), rest)

define sequence(premises : D.List[Formula], m : Structure, inputs : D.List[Assignment]) : D.List[Assignment] !{} =
    case premises
        D.Nil =>
            return inputs
        D.Cons(a, rest) =>
            let next <- continue_all(m, a, inputs)
            sequence(rest, m, next)

define judgment_variables(premises : D.List[Formula], conclusion : Formula) : D.List[String] !{} =
    let start <- variables(conclusion, D.Nil)
    collect(premises, start)
where
    define collect(rest : D.List[Formula], acc : D.List[String]) : D.List[String] !{} =
        case rest
            D.Nil =>
                return acc
            D.Cons(x, more) =>
                let next <- variables(x, acc)
                collect(more, next)

family DynamicFormula : Type = Formula

module Equality : L.Equality
    export family Formula : Type = DynamicFormula
    export define same_formula(a : DynamicFormula, b : DynamicFormula) : Bool !{} =
        formula_eq(a, b)

#! Dynamic predicate logic: formulas, list contexts read as sequences, finite
#! models, and dynamic satisfaction.
export module DPL
    module Lists = L.ListContexts(Equality)
    export family Formula : Type = DynamicFormula
    export family Context : Type = D.List[DynamicFormula]
    export family Model : Type = Structure
    export family Value : Type = D.Result[Problem, D.List[Assignment * Assignment]]

    export define same_formula(a : DynamicFormula, b : DynamicFormula) : Bool !{} =
        formula_eq(a, b)

    #! The relation a formula denotes, over the assignments to its variables.
    export define value(m : Structure, a : DynamicFormula) : D.Result[Problem, D.List[Assignment * Assignment]] !{} =
        let Domain(size, _) = m
        let problem <- interpreted(m, a)
        case problem
            D.Some(p) =>
                return D.Err(p)
            D.None =>
                let xs <- variables(a, D.Nil)
                let gs <- all_assignments(xs, size)
                let rows <- pairs(m, a, gs)
                return D.Ok(rows)

    define pairs(m : Structure, a : DynamicFormula, gs : D.List[Assignment]) : D.List[Assignment * Assignment] !{} =
        case gs
            D.Nil =>
                return D.Nil
            D.Cons(g, rest) =>
                let hs <- outputs(m, a, g)
                let here <- tag(g, hs)
                let more <- pairs(m, a, rest)
                D.append[Assignment * Assignment](here, more)

    define tag(g : Assignment, hs : D.List[Assignment]) : D.List[Assignment * Assignment] !{} =
        case hs
            D.Nil =>
                return D.Nil
            D.Cons(h, rest) =>
                let more <- tag(g, rest)
                return D.Cons((g, h), more)

    #! Dynamic satisfaction, or no value when the model does not interpret a
    #! predicate of the judgment.
    export define satisfies(m : Structure, premises : D.List[DynamicFormula], conclusion : DynamicFormula) : L.Status !{} =
        let Domain(size, _) = m
        let problem <- all_interpreted(m, D.Cons(conclusion, premises))
        case problem
            D.Some(_) =>
                return L.NoValue
            D.None =>
                let xs <- judgment_variables(premises, conclusion)
                let gs <- all_assignments(xs, size)
                let hs <- sequence(premises, m, gs)
                let ok <- every_continues(m, conclusion, hs)
                if ok then
                    return L.Satisfied
                else
                    return L.Unsatisfied

    export define single(a : DynamicFormula) : D.List[DynamicFormula] !{} =
        Lists.single(a)

    export define weakenings(g : D.List[DynamicFormula], a : DynamicFormula) : D.List[D.List[DynamicFormula]] !{} =
        Lists.weakenings(g, a)

    export define cuts(outer : D.List[DynamicFormula], a : DynamicFormula, inner : D.List[DynamicFormula]) : D.List[D.List[DynamicFormula]] !{} =
        Lists.cuts(outer, a, inner)
```

## The structural laws fail

The tests use two models over $\{0, 1\}$: in `mixed`, $P$ holds of $0$ only and $Q$ of both; in `full`, $P$ holds of
both and $Q$ of neither. Entailment is consequence in both.

- $\neg Px \wedge \exists x\, Px$ does not entail itself. From an input with $x$ outside $P$, the formula resets $x$
  into $P$, and from that output $\neg Px$ has no output.
- $\exists x\, Px \vdash Px$ holds, since the existential binds $x$ across the boundary between premise and
  conclusion. Adding $\exists x\, \neg Px$ after the premise resets $x$ and breaks the binding, so monotonicity fails.
- $\exists y\, Py \vdash \exists x\, Px$ and $\exists x\, Px \vdash Px$ hold, while $\exists y\, Py \vdash Px$ does not,
  so transitivity fails.
- Formulas without quantifiers are tests, and among them weakening holds: $Px \wedge Qx \vdash Px$ survives adding
  $Qx$.

A judgment with a predicate neither model interprets is unvalued. It is undecided under reflexivity, and not a
counterexample.

```qvr
#! Domain {0, 1}; P holds of 0 only, Q of both.
define mixed() : Structure !{} =
    return Domain(2, D.Cons(("P", D.Cons(D.Cons(0, D.Nil), D.Nil)), D.Cons(("Q", D.Cons(D.Cons(0, D.Nil), D.Cons(D.Cons(1, D.Nil), D.Nil))), D.Nil)))

#! Domain {0, 1}; P holds of both, Q of neither.
define full() : Structure !{} =
    return Domain(2, D.Cons(("P", D.Cons(D.Cons(0, D.Nil), D.Cons(D.Cons(1, D.Nil), D.Nil))), D.Cons(("Q", (D.Nil : D.List[D.List[Int]])), D.Nil)))

module Class : L.ModelClass
    export family Model : Type = Structure
    export define members() : D.List[Structure] !{} =
        let m <- mixed()
        let n <- full()
        return D.Cons(m, D.Cons(n, D.Nil))

module Entails = L.Consequence(DPL, Class)
module DPLLaws = L.Laws(Entails, DPL)
module DPLVerdicts = L.VerdictLaws(Entails)

define px() : Formula !{} =
    return Pred("P", D.Cons("x", D.Nil))

define py() : Formula !{} =
    return Pred("P", D.Cons("y", D.Nil))

define unstable() : Formula !{} =
    let p <- px()
    return And(Not(p), Exists("x", p))

define reflexivity_fails() : Bool !{} =
    let a <- unstable()
    let p <- px()
    let found <- DPLLaws.reflexivity(D.Cons(p, D.Cons(a, D.Nil)))
    case found
        L.Fails(b) =>
            formula_eq(b, a)
        _ =>
            return false

define binding_across_sentences() : Bool !{} =
    let p <- px()
    let v <- Entails.entails(D.Cons(Exists("x", p), D.Nil), p)
    Entails.holds(v)

define monotonicity_fails() : Bool !{} =
    let p <- px()
    let ex = Exists("x", p)
    let other = Exists("x", Not(p))
    let base = D.Cons((D.Cons(ex, D.Nil), p), D.Nil)
    let found <- DPLLaws.monotonicity(base, D.Cons(other, D.Nil))
    case found
        L.Fails((D.Cons(first, D.Cons(second, D.Nil)), _)) =>
            let a <- formula_eq(first, ex)
            let b <- formula_eq(second, other)
            return a && b
        _ =>
            return false

define transitivity_fails() : Bool !{} =
    let p <- px()
    let q <- py()
    let ex = Exists("x", p)
    let ey = Exists("y", q)
    let cut = D.Cons((D.Cons(ey, D.Nil), ex, D.Cons(ex, D.Nil), p), D.Nil)
    let found <- DPLLaws.transitivity(cut)
    case found
        L.Fails((D.Cons(premise, D.Nil), conclusion)) =>
            let a <- formula_eq(premise, ey)
            let b <- formula_eq(conclusion, p)
            return a && b
        _ =>
            return false

define static_fragment_monotone() : Bool !{} =
    let p <- px()
    let q = Pred("Q", D.Cons("x", D.Nil))
    let base = D.Cons((D.Cons(And(p, q), D.Nil), p), D.Nil)
    let found <- DPLLaws.monotonicity(base, D.Cons(q, D.Nil))
    L.clean[D.List[Formula] * Formula](found)

define relation_size() : Int !{} =
    let m <- mixed()
    let a <- unstable()
    let r <- DPL.value(m, a)
    case r
        D.Ok(pairs) =>
            D.length[Assignment * Assignment](pairs)
        D.Err(_) =>
            return -1

define uninterpreted() : Bool !{} =
    let r = Pred("R", D.Cons("x", D.Nil))
    let found <- DPLLaws.reflexivity(D.Cons(r, D.Nil))
    let m <- mixed()
    let v <- DPL.value(m, r)
    let s <- DPL.satisfies(m, D.Cons(r, D.Nil), r)
    case (found, v)
        (L.Undecided(_), D.Err(Uninterpreted("R"))) =>
            return s == L.NoValue
        _ =>
            return false

define wrong_arity() : Bool !{} =
    let m <- mixed()
    let v <- DPL.value(m, Pred("P", D.Cons("x", D.Cons("y", D.Nil))))
    case v
        D.Err(WrongArity("P", 2)) =>
            return true
        _ =>
            return false

define verdicts_exclusive() : Bool !{} =
    let p <- px()
    let a <- unstable()
    let r = Pred("R", D.Cons("x", D.Nil))
    let v <- Entails.entails(D.Cons(Exists("x", p), D.Nil), p)
    let w <- Entails.entails(D.Cons(a, D.Nil), a)
    let u <- Entails.entails(D.Cons(r, D.Nil), r)
    let found <- DPLVerdicts.exclusive(D.Cons(v, D.Cons(w, D.Cons(u, D.Nil))))
    L.clean[L.Survey[Structure]](found)

test "DPL is not reflexive: ¬Px ∧ ∃x Px does not entail itself" =
    expect reflexivity_fails()

test "an existential binds across the sentence boundary" =
    expect binding_across_sentences()

test "DPL is not monotone" =
    expect monotonicity_fails()

test "DPL is not transitive" =
    expect transitivity_fails()

test "the static fragment keeps weakening" =
    expect static_fragment_monotone()

test "¬Px ∧ ∃x Px relates the one input outside P to the one output inside" =
    expect relation_size() == 1

test "an uninterpreted predicate has no value, and is not a counterexample" =
    expect uninterpreted()
    expect wrong_arity()

test "no verdict both holds and is refuted" =
    expect verdicts_exclusive()
```
