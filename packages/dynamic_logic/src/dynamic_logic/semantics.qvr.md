---
title: "Formulas and relations between assignments"
description: "The formulas and finite models of dynamic predicate logic, the relation between assignments each formula denotes, and the processing of a sequence of premises."
---

This module gives the formulas and models of [`dynamic_logic`](../dynamic_logic.qvr.md) and computes the relation
between assignments that each formula denotes in a model.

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

Structural equality is not derived for a family with list fields, so `formula_eq` is written out, comparing argument
lists with the standard library's `List.eq`.

```qvr
#! Syntactic equality of formulas.
export define formula_eq(a : Formula, b : Formula) : Bool !{} =
    case (a, b)
        (Pred(p, xs), Pred(q, ys)) =>
            let args <- D.List.eq[String](D.eq_string, xs, ys)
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
    D.lookup[String, D.List[D.List[Int]]](D.eq_string, name, preds)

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
                    let fits <- D.all[D.List[Int]](of_length, ts)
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
    define of_length(t : D.List[Int]) : Bool !{} =
        let k <- D.length[Int](t)
        case a
            Pred(_, args) =>
                let n <- D.length[String](args)
                return k == n
            _ =>
                return false
    define both(x : Formula, y : Formula) : D.Option[Problem] !{} =
        let left <- interpreted(m, x)
        case left
            D.Some(_) =>
                return left
            D.None =>
                interpreted(m, y)

#! The first predicate of the formulas that `m` does not interpret.
export define all_interpreted(m : Structure, xs : D.List[Formula]) : D.Option[Problem] !{} =
    D.fold_left[Formula, D.Option[Problem]](first, D.None, xs)
where
    define first(found : D.Option[Problem], a : Formula) : D.Option[Problem] !{} =
        case found
            D.Some(_) =>
                return found
            D.None =>
                interpreted(m, a)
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
recursion on $A$, and continues from each input with the standard library's `map`, `concat` and `all`. The variables
and the domain are runtime data of a judgment and a model, so the relation is computed from a given input rather than
declared as a QVR relation over a fixed carrier.

```qvr
define get(entries : D.List[String * Int], x : String) : D.Option[Int] !{} =
    D.lookup[String, Int](D.eq_string, x, entries)

# The entries with `x` set to `d`, in place if `x` has an entry and at the end
# otherwise.
define set(entries : D.List[String * Int], x : String, d : Int) : D.List[String * Int] !{} =
    let present <- get(entries, x)
    case present
        D.Some(_) =>
            D.List.map[String * Int, String * Int](update, entries)
        D.None =>
            D.append[String * Int](entries, D.Cons((x, d), D.Nil))
where
    define update(entry : String * Int) : String * Int !{} =
        let (y, e) = entry
        if y == x then
            return (x, d)
        else
            return (y, e)

define read_all(entries : D.List[String * Int], xs : D.List[String]) : D.Option[D.List[Int]] !{} =
    let found <- D.List.map[String, D.Option[Int]](read, xs)
    let complete <- D.all[D.Option[Int]](assigned, found)
    if complete then
        let values <- D.filter_map[D.Option[Int], Int](keep_value, found)
        return D.Some(values)
    else
        return D.None
where
    define read(x : String) : D.Option[Int] !{} =
        get(entries, x)
    define assigned(o : D.Option[Int]) : Bool !{} =
        D.is_some[Int](o)
    define keep_value(o : D.Option[Int]) : D.Option[Int] !{} =
        return o

define same_ints(xs : D.List[Int], ys : D.List[Int]) : Bool !{} =
    D.List.eq[Int](D.eq_int, xs, ys)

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

#! The outputs of `a` from the input `g`.
export define outputs(m : Structure, a : Formula, g : Assignment) : D.List[Assignment] !{} =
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
            let ks <- resets(g, v, size)
            continue_all(m, x, ks)
        Forall(v, x) =>
            let ks <- resets(g, v, size)
            let ok <- every_continues(m, x, ks)
            test_only(ok, g)
where
    define test_only(ok : Bool, h : Assignment) : D.List[Assignment] !{} =
        if ok then
            return D.Cons(h, D.Nil)
        else
            return D.Nil

#! The outputs of `a` from each of the inputs, in order.
export define continue_all(m : Structure, a : Formula, inputs : D.List[Assignment]) : D.List[Assignment] !{} =
    let each <- D.List.map[Assignment, D.List[Assignment]](from, inputs)
    D.concat[Assignment](each)
where
    define from(h : Assignment) : D.List[Assignment] !{} =
        outputs(m, a, h)

#! Whether `a` has an output from every input.
export define every_continues(m : Structure, a : Formula, inputs : D.List[Assignment]) : Bool !{} =
    D.all[Assignment](continues, inputs)
where
    define continues(h : Assignment) : Bool !{} =
        let here <- outputs(m, a, h)
        let none <- is_empty(here)
        return not none

define resets(g : Assignment, v : String, size : Int) : D.List[Assignment] !{} =
    let entities <- D.range(0, size)
    D.List.map[Int, Assignment](reset, entities)
where
    define reset(d : Int) : Assignment !{} =
        let Assigned(entries) = g
        let changed <- set(entries, v, d)
        return Assigned(changed)
```

## Variables, assignments and sequences

A judgment is evaluated over every assignment to its variables. `variables` collects the variables of a formula by
recursion on it, `all_assignments` lists the assignments over a finite domain, and `sequence` processes premises in
order, each from the outputs of the last.

```qvr
#! The variables of `a` not in `acc`, added to it.
export define variables(a : Formula, acc : D.List[String]) : D.List[String] !{} =
    case a
        Pred(_, args) =>
            D.fold_left[String, D.List[String]](add, acc, args)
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
            let l <- add(acc, v)
            variables(x, l)
        Forall(v, x) =>
            let l <- add(acc, v)
            variables(x, l)
where
    define add(seen : D.List[String], x : String) : D.List[String] !{} =
        let present <- D.member[String](D.eq_string, x, seen)
        if present then
            return seen
        else
            return D.Cons(x, seen)

#! Every assignment of entities to the variables, the first variable varying
#! slowest.
export define all_assignments(xs : D.List[String], size : Int) : D.List[Assignment] !{} =
    let backwards <- D.reverse[String](xs)
    D.fold_left[String, D.List[Assignment]](spread, D.Cons(Assigned(D.Nil), D.Nil), backwards)
where
    define spread(tails : D.List[Assignment], x : String) : D.List[Assignment] !{} =
        let entities <- D.range(0, size)
        let each <- D.List.map[Int, D.List[Assignment]](at, entities)
        D.concat[Assignment](each)
    where
        define at(d : Int) : D.List[Assignment] !{} =
            D.List.map[Assignment, Assignment](prefix, tails)
        where
            define prefix(t : Assignment) : Assignment !{} =
                let Assigned(entries) = t
                return Assigned(D.Cons((x, d), entries))

#! The outputs of the premises processed in order from the inputs.
export define sequence(premises : D.List[Formula], m : Structure, inputs : D.List[Assignment]) : D.List[Assignment] !{} =
    D.fold_left[Formula, D.List[Assignment]](next, inputs, premises)
where
    define next(hs : D.List[Assignment], a : Formula) : D.List[Assignment] !{} =
        continue_all(m, a, hs)

#! The variables of a judgment, the conclusion's first.
export define judgment_variables(premises : D.List[Formula], conclusion : Formula) : D.List[String] !{} =
    let start <- variables(conclusion, D.Nil)
    D.fold_left[Formula, D.List[String]](collect, start, premises)
where
    define collect(acc : D.List[String], x : Formula) : D.List[String] !{} =
        variables(x, acc)
```

## Tests

Equality distinguishes formulas by their argument lists. An existential resets its variable to every entity, and
a sequence passes the outputs of one premise to the next: from the empty assignment, $\exists x\, Px ; Px$ has the
outputs of $\exists x\, Px$.

```qvr
define one_place() : Structure !{} =
    return Domain(2, D.Cons(("P", D.Cons(D.Cons(0, D.Nil), D.Nil)), D.Nil))

define equality() : Bool !{} =
    let a = Pred("P", D.Cons("x", D.Nil))
    let b = Pred("P", D.Cons("x", D.Cons("y", D.Nil)))
    let same <- formula_eq(Exists("x", a), Exists("x", a))
    let different <- formula_eq(a, b)
    return same && not different

define processing() : Bool !{} =
    let m <- one_place()
    let p = Pred("P", D.Cons("x", D.Nil))
    let start = D.Cons(Assigned(D.Nil), D.Nil)
    let reset <- outputs(m, Exists("x", Pred("P", D.Cons("x", D.Nil))), Assigned(D.Nil))
    let both <- sequence(D.Cons(Exists("x", p), D.Cons(p, D.Nil)), m, start)
    let gs <- all_assignments(D.Cons("x", D.Cons("y", D.Nil)), 2)
    let n <- D.length[Assignment](gs)
    let k <- D.length[Assignment](reset)
    let j <- D.length[Assignment](both)
    return k == 1 && j == 1 && n == 4

test "formulas are equal exactly when their structure is" =
    expect equality()

test "a sequence continues from the outputs of each premise" =
    expect processing()
```
