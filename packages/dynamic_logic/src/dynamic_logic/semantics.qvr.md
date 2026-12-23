---
title: "Formulas and relations between assignments"
description: "The formulas and finite models of dynamic predicate logic, the relation between assignments each formula denotes, and the processing of a sequence of premises."
---

A formula of dynamic predicate logic relates an input assignment to the output assignments that it can produce. This module defines the formulas and models used by [`dynamic_logic`](../dynamic_logic.qvr.md) and computes, for a formula and an input, the list of outputs to which the formula relates that input. The semantics is that of [Groenendijk and Stokhof (1991)](https://doi.org/10.1007/BF00628304), restricted to finite domains.

## Formulas and models

The formulas are those of first-order logic without function symbols:

$$
A, B ::= P(x_1, \dots, x_n) \mid \neg A \mid A \wedge B \mid A \vee B \mid A \rightarrow B \mid \exists x\, A \mid \forall x\, A.
$$

A model `Domain(n, preds)` has the domain $\{0, \dots, n - 1\}$ and lists, for each predicate it interprets, the tuples of entities of which the predicate holds. Write $I(P)$ for the set of tuples listed for $P$. A formula that contains a predicate the model does not list, or a listed predicate one of whose tuples differs in length from the argument list, has no value in the model, and `Problem` records which of the two cases arose.

The formulas are the syntax `Dynamic`, in which an argument list is a term of the sort `Vars`, built from `NoVars` and `More`, and `names` lists its variables in order. An assignment `Assigned(entries)` is a list of pairs of a variable and an entity. Lookup reads the first entry for a variable, and the operations below keep at most one entry for each variable.

```qvr
import std.data as D

#! The formulas of DPL, with argument lists as their own sort.
export syntax Dynamic
    sorts
        Formula : object
        Vars : object
        Name : data
    constructors
        NoVars : -> Vars
        More : Name, Vars -> Vars
        Pred : Name, Vars -> Formula
        Not : Formula -> Formula
        And : Formula, Formula -> Formula
        Or : Formula, Formula -> Formula
        Implies : Formula, Formula -> Formula
        Exists : Name, Formula -> Formula
        Forall : Name, Formula -> Formula

deriving (Fold) for Dynamic.Formula
deriving (Fold) for Dynamic.Vars

export family Formula : Type = Dynamic.Formula
export family Vars : Type = Dynamic.Vars

#! The variables of an argument list, in order.
export define names(vs : Vars) : D.List[String] !{} =
    Dynamic.Vars.fold[D.List[String]](none, more, vs)
where
    define none() : D.List[String] !{} =
        return D.Nil
    define more(x : String, rest : D.List[String]) : D.List[String] !{} =
        return D.Cons(x, rest)

#! A domain {0, ..., size - 1} and the tuples each listed predicate holds of.
export family Structure : Type
    constructor Domain : Int * D.List[String * D.List[D.List[Int]]] -> Structure

#! Entities for the variables of a judgment.
export family Assignment : Type
    constructor Assigned : D.List[String * Int] -> Assignment

#! Why a formula has no value in a model, or why an assignment is not an
#! input from which it can be evaluated.
export family Problem : Type deriving (Eq, Show)
    constructor Uninterpreted : String -> Problem
    constructor WrongArity : String * Int -> Problem
    # A predicate lists a tuple with an entity outside the domain.
    constructor OutsideDomain : String * Int -> Problem
    # An assignment gives a variable an entity outside the domain.
    constructor UnknownEntity : String * Int -> Problem
    # A formula reads a variable before binding it, and the input does not
    # assign it.
    constructor Unassigned : String -> Problem
```

`formula_eq(a, b)` is syntactic equality of formulas: it returns true when the two formulas have the same constructors, predicate names, argument lists and bound variable names in the same positions, so it distinguishes formulas that differ only in the name of a bound variable. It is the structural equality of the syntax `Dynamic`.

```qvr
#! Syntactic equality of formulas.
export define formula_eq(a : Formula, b : Formula) : Bool !{} =
    Dynamic.Formula.eq(a, b)
```

`interpreted(m, a)` returns `D.None` when `m` interprets every predicate of `a` at the arity `a` uses. Otherwise it returns the first problem in left-to-right order: `Uninterpreted(P)` when `m` does not list $P$, `WrongArity(P, n)` when `a` applies $P$ to $n$ arguments and some tuple listed for $P$ does not have length $n$, and, after the arity check, `OutsideDomain(P, d)` for the first entity $d$ in a tuple listed for $P$ that does not belong to the domain. A predicate listed with no tuples passes the check at every arity. `all_interpreted(m, xs)` returns the first problem among the formulas `xs`, in list order.

`DPL` in the root module computes the semantics below only for formulas that pass this check, and so every predicate it evaluates has a listed extension.

```qvr
define extension(preds : D.List[String * D.List[D.List[Int]]], name : String) : D.Option[D.List[D.List[Int]]] !{} =
    D.lookup[String, D.List[D.List[Int]]](D.eq_string, name, preds)

#! The first predicate of `a` that `m` does not interpret at its arity, or
#! that it lists with a tuple outside its domain.
export define interpreted(m : Structure, a : Formula) : D.Option[Problem] !{} =
    Dynamic.Formula.fold[D.Option[Problem]](predicate, same, either, either, either, bound, bound, a)
where
    define predicate(name : String, vars : Vars) : D.Option[Problem] !{} =
        let args <- names(vars)
        predicate_listed(name, args)
    define predicate_listed(name : String, args : D.List[String]) : D.Option[Problem] !{} =
        let Domain(_, preds) = m
        let found <- extension(preds, name)
        let n <- D.length[String](args)
        case found
            D.None =>
                return D.Some(Uninterpreted(name))
            D.Some(ts) =>
                let fits <- D.all[D.List[Int]](of_length, ts)
                if fits then
                    let entities <- D.concat[Int](ts)
                    let stray <- D.find[Int](outside, entities)
                    case stray
                        D.Some(e) =>
                            return D.Some(OutsideDomain(name, e))
                        D.None =>
                            return D.None
                else
                    return D.Some(WrongArity(name, n))
    where
        define of_length(t : D.List[Int]) : Bool !{} =
            let k <- D.length[Int](t)
            let n <- D.length[String](args)
            return k == n
        define outside(e : Int) : Bool !{} =
            let Domain(size, _) = m
            return e < 0 || e >= size
    define same(x : D.Option[Problem]) : D.Option[Problem] !{} =
        return x
    define either(x : D.Option[Problem], y : D.Option[Problem]) : D.Option[Problem] !{} =
        case x
            D.Some(_) =>
                return x
            D.None =>
                return y
    define bound(v : String, x : D.Option[Problem]) : D.Option[Problem] !{} =
        return x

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

where $;$ is relational composition. Conjunction and the existential quantifier pass on their outputs. The other five forms are *tests* in the terminology of Groenendijk and Stokhof (1991): they relate an input only to itself.

`outputs(m, a, g)` returns, inside `D.Ok`, the list of the $h$ with $(g, h) \in [\![A]\!]$. An output appears once for each way of reaching it, so the list may contain repetitions. `continue_all(m, a, inputs)` concatenates the outputs of `a` from each input in order, and `every_continues(m, a, inputs)` is true when `a` has at least one output from every input. The private function `run` computes the relation as the derived fold of the formula, with one clause for each line of the display, using `map`, `concat` and `all` from the standard library. The variables and the domain are runtime data of a judgment and a model, and so the relation is computed from a given input and is not declared as a QVR relation over a fixed carrier.

The displayed semantics presupposes three conditions, and the three operations check them before they run. First, `m` must interpret `a`, in the sense that `interpreted(m, a)` is `D.None`. Second, every entity that an input assigns must belong to the domain. Third, an input must assign every variable that `a` reads before binding it. Without these checks, an atomic formula with an unlisted predicate or an unassigned argument would have no outputs, and its negation would thus have one. When a condition fails, each operation returns `D.Err` with the first problem: the problem that `interpreted` reports, `UnknownEntity(x, d)` for an input that assigns the entity $d$ outside the domain to $x$, or `Unassigned(x)`. The existential and universal cases extend an assignment that has no entry for the bound variable.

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

# The predicate is interpreted and every argument is assigned: the checks of
# the exported operations below ensure both.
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

#! A relation between assignments, as the outputs it relates an input to.
family Relation : Type = Assignment -> D.List[Assignment] !{}

# The relation that `a` denotes in `m`, for a formula `m` interprets, read
# from an input that assigns every variable `a` reads before binding it: one
# clause of the semantics for each connective.
define run(m : Structure, a : Formula, g : Assignment) : D.List[Assignment] !{} =
    let r <- Dynamic.Formula.fold[Relation](atomic, negation, conjunction, disjunction, implication, existential, universal, a)
    r(g)
where
    define test_only(ok : Bool, h : Assignment) : D.List[Assignment] !{} =
        if ok then
            return D.Cons(h, D.Nil)
        else
            return D.Nil
    define continues(r : Relation, h : Assignment) : Bool !{} =
        let outs <- r(h)
        let none <- is_empty(outs)
        return not none
    define atomic(name : String, vars : Vars) : Relation !{} =
        let args <- names(vars)
        atomic_listed(name, args)
    define atomic_listed(name : String, args : D.List[String]) : Relation !{} =
        return check
    where
        define check(h : Assignment) : D.List[Assignment] !{} =
            let ok <- holds_of(m, name, args, h)
            test_only(ok, h)
    define negation(x : Relation) : Relation !{} =
        return check
    where
        define check(h : Assignment) : D.List[Assignment] !{} =
            let ok <- continues(x, h)
            test_only(not ok, h)
    define conjunction(x : Relation, y : Relation) : Relation !{} =
        return compose
    where
        define compose(h : Assignment) : D.List[Assignment] !{} =
            let middle <- x(h)
            let each <- D.List.map[Assignment, D.List[Assignment]](y, middle)
            D.concat[Assignment](each)
    define disjunction(x : Relation, y : Relation) : Relation !{} =
        return check
    where
        define check(h : Assignment) : D.List[Assignment] !{} =
            let left <- continues(x, h)
            let right <- continues(y, h)
            test_only(left || right, h)
    define implication(x : Relation, y : Relation) : Relation !{} =
        return check
    where
        define check(h : Assignment) : D.List[Assignment] !{} =
            let middle <- x(h)
            let ok <- D.all[Assignment](goes_on, middle)
            test_only(ok, h)
        define goes_on(k : Assignment) : Bool !{} =
            continues(y, k)
    define existential(v : String, x : Relation) : Relation !{} =
        return reset_then
    where
        define reset_then(h : Assignment) : D.List[Assignment] !{} =
            let Domain(size, _) = m
            let ks <- resets(h, v, size)
            let each <- D.List.map[Assignment, D.List[Assignment]](x, ks)
            D.concat[Assignment](each)
    define universal(v : String, x : Relation) : Relation !{} =
        return check
    where
        define check(h : Assignment) : D.List[Assignment] !{} =
            let Domain(size, _) = m
            let ks <- resets(h, v, size)
            let ok <- D.all[Assignment](goes_on, ks)
            test_only(ok, h)
        define goes_on(k : Assignment) : Bool !{} =
            continues(x, k)

define run_all(m : Structure, a : Formula, inputs : D.List[Assignment]) : D.List[Assignment] !{} =
    let each <- D.List.map[Assignment, D.List[Assignment]](from, inputs)
    D.concat[Assignment](each)
where
    define from(h : Assignment) : D.List[Assignment] !{} =
        run(m, a, h)

define run_every(m : Structure, a : Formula, inputs : D.List[Assignment]) : Bool !{} =
    D.all[Assignment](continues, inputs)
where
    define continues(h : Assignment) : Bool !{} =
        let here <- run(m, a, h)
        let none <- is_empty(here)
        return not none

# What a formula reads before binding and what it binds, from the variables
# bound already: the variables it reads, in the order `run` reads them, and
# those bound after it.
family Scope : Type = D.List[String] -> D.List[String] * D.List[String] !{}

define scope(a : Formula) : Scope !{} =
    Dynamic.Formula.fold[Scope](atomic, negation, conjunction, disjunction, conjunction_test, existential, universal, a)
where
    define atomic(name : String, vars : Vars) : Scope !{} =
        let args <- names(vars)
        atomic_listed(name, args)
    define atomic_listed(name : String, args : D.List[String]) : Scope !{} =
        return read
    where
        define read(bound : D.List[String]) : D.List[String] * D.List[String] !{} =
            let free <- D.filter[String](unbound, args)
            return (free, bound)
        where
            define unbound(x : String) : Bool !{} =
                let present <- D.member[String](D.eq_string, x, bound)
                return not present
    define negation(x : Scope) : Scope !{} =
        return read
    where
        define read(bound : D.List[String]) : D.List[String] * D.List[String] !{} =
            let (inside, _) <- x(bound)
            return (inside, bound)
    define conjunction(x : Scope, y : Scope) : Scope !{} =
        return read
    where
        define read(bound : D.List[String]) : D.List[String] * D.List[String] !{} =
            let (first, after) <- x(bound)
            let (second, last) <- y(after)
            let both <- D.append[String](first, second)
            return (both, last)
    define disjunction(x : Scope, y : Scope) : Scope !{} =
        return read
    where
        define read(bound : D.List[String]) : D.List[String] * D.List[String] !{} =
            let (first, _) <- x(bound)
            let (second, _) <- y(bound)
            let both <- D.append[String](first, second)
            return (both, bound)
    define conjunction_test(x : Scope, y : Scope) : Scope !{} =
        return read
    where
        define read(bound : D.List[String]) : D.List[String] * D.List[String] !{} =
            let (first, after) <- x(bound)
            let (second, _) <- y(after)
            let both <- D.append[String](first, second)
            return (both, bound)
    define existential(v : String, x : Scope) : Scope !{} =
        return read
    where
        define read(bound : D.List[String]) : D.List[String] * D.List[String] !{} =
            x(D.Cons(v, bound))
    define universal(v : String, x : Scope) : Scope !{} =
        return read
    where
        define read(bound : D.List[String]) : D.List[String] * D.List[String] !{} =
            let (inside, _) <- x(D.Cons(v, bound))
            return (inside, bound)

# The variables that `a` reads before binding them, given that the variables
# in `bound` are bound already, in the order `run` reads them.
define reads(a : Formula, bound : D.List[String]) : D.List[String] !{} =
    let s <- scope(a)
    let (read, _) <- s(bound)
    return read

# The variables of `bound` together with those that every output of `a`
# assigns.
define binding(a : Formula, bound : D.List[String]) : D.List[String] !{} =
    let s <- scope(a)
    let (_, after) <- s(bound)
    return after

# The variables a sequence of premises reads before binding them.
define sequence_reads(premises : D.List[Formula]) : D.List[String] !{} =
    let (needed, _) <- D.fold_left[Formula, D.List[String] * D.List[String]](step, ((D.Nil : D.List[String]), (D.Nil : D.List[String])), premises)
    return needed
where
    define step(state : D.List[String] * D.List[String], a : Formula) : D.List[String] * D.List[String] !{} =
        let (needed, bound) = state
        let here <- reads(a, bound)
        let more <- D.append[String](needed, here)
        let after <- binding(a, bound)
        return (more, after)

# The first input that gives a variable an entity outside the domain of `m`,
# or that leaves unassigned a variable of `needed`.
define inputs_problem(m : Structure, needed : D.List[String], inputs : D.List[Assignment]) : D.Option[Problem] !{} =
    D.fold_left[Assignment, D.Option[Problem]](first, D.None, inputs)
where
    define first(found : D.Option[Problem], g : Assignment) : D.Option[Problem] !{} =
        case found
            D.Some(_) =>
                return found
            D.None =>
                input_problem(g)
    define input_problem(g : Assignment) : D.Option[Problem] !{} =
        let Assigned(entries) = g
        let stray <- D.find[String * Int](outside, entries)
        case stray
            D.Some((x, d)) =>
                return D.Some(UnknownEntity(x, d))
            D.None =>
                let missing <- D.find[String](unassigned, needed)
                case missing
                    D.Some(x) =>
                        return D.Some(Unassigned(x))
                    D.None =>
                        return D.None
    where
        define outside(entry : String * Int) : Bool !{} =
            let Domain(size, _) = m
            let (_, d) = entry
            return d < 0 || d >= size
        define unassigned(x : String) : Bool !{} =
            let Assigned(entries) = g
            let found <- get(entries, x)
            let present <- D.is_some[Int](found)
            return not present

# The first problem with evaluating `a` in `m` from the inputs.
define problem_of(m : Structure, a : Formula, inputs : D.List[Assignment]) : D.Option[Problem] !{} =
    let unlisted <- interpreted(m, a)
    case unlisted
        D.Some(_) =>
            return unlisted
        D.None =>
            let needed <- reads(a, D.Nil)
            inputs_problem(m, needed, inputs)

#! The outputs of `a` from the input `g`, or the first problem: a predicate
#! of `a` that `m` does not interpret (see `interpreted`), an entity of `g`
#! outside the domain, or a variable that `a` reads before binding it and `g`
#! does not assign.
export define outputs(m : Structure, a : Formula, g : Assignment) : D.Result[Problem, D.List[Assignment]] !{} =
    let found <- problem_of(m, a, D.Cons(g, D.Nil))
    case found
        D.Some(p) =>
            return D.Err(p)
        D.None =>
            let hs <- run(m, a, g)
            return D.Ok(hs)

#! The outputs of `a` from each of the inputs, in order, or the first problem
#! as for `outputs`.
export define continue_all(m : Structure, a : Formula, inputs : D.List[Assignment]) : D.Result[Problem, D.List[Assignment]] !{} =
    let found <- problem_of(m, a, inputs)
    case found
        D.Some(p) =>
            return D.Err(p)
        D.None =>
            let hs <- run_all(m, a, inputs)
            return D.Ok(hs)

#! Whether `a` has an output from every input, or the first problem as for
#! `outputs`.
export define every_continues(m : Structure, a : Formula, inputs : D.List[Assignment]) : D.Result[Problem, Bool] !{} =
    let found <- problem_of(m, a, inputs)
    case found
        D.Some(p) =>
            return D.Err(p)
        D.None =>
            let ok <- run_every(m, a, inputs)
            return D.Ok(ok)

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

A judgment is evaluated over every assignment to its variables. The following definitions list those variables and assignments and process a sequence of premises.

`variables(a, acc)` adds to `acc` each variable of `a`, free or bound, that `acc` does not already contain, and `judgment_variables(premises, conclusion)` collects the variables of the conclusion and then those of each premise. `all_assignments(xs, size)` lists every assignment of the entities $0, \dots, \mathit{size} - 1$ to the variables `xs`, which gives $\mathit{size}^{k}$ assignments for $k$ distinct variables, with the first variable varying slowest. `sequence(premises, m, inputs)` processes the premises in order, each from the outputs of the one before it. It returns `D.Ok(inputs)` when there are no premises, and it returns `D.Err` under the same conditions as `outputs`, where a variable that an existential quantifier binds in an earlier premise counts as bound in the later ones.

```qvr
# A formula as the step that adds its variables to those already collected.
family Collect : Type = D.List[String] -> D.List[String] !{}

#! The variables of `a` not in `acc`, added to it.
export define variables(a : Formula, acc : D.List[String]) : D.List[String] !{} =
    let collect <- Dynamic.Formula.fold[Collect](atomic, negation, both, both, both, binder, binder, a)
    collect(acc)
where
    define add(seen : D.List[String], x : String) : D.List[String] !{} =
        let present <- D.member[String](D.eq_string, x, seen)
        if present then
            return seen
        else
            return D.Cons(x, seen)
    define atomic(name : String, vars : Vars) : Collect !{} =
        let args <- names(vars)
        atomic_listed(name, args)
    define atomic_listed(name : String, args : D.List[String]) : Collect !{} =
        return collect
    where
        define collect(seen : D.List[String]) : D.List[String] !{} =
            D.fold_left[String, D.List[String]](add, seen, args)
    define negation(x : Collect) : Collect !{} =
        return x
    define both(x : Collect, y : Collect) : Collect !{} =
        return collect
    where
        define collect(seen : D.List[String]) : D.List[String] !{} =
            let left <- x(seen)
            y(left)
    define binder(v : String, x : Collect) : Collect !{} =
        return collect
    where
        define collect(seen : D.List[String]) : D.List[String] !{} =
            let with_v <- add(seen, v)
            x(with_v)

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

#! The outputs of the premises processed in order from the inputs, or the
#! first problem: a premise that `m` does not interpret, an entity of an
#! input outside the domain, or a variable that a premise reads before any
#! premise binds it and an input does not assign.
export define sequence(premises : D.List[Formula], m : Structure, inputs : D.List[Assignment]) : D.Result[Problem, D.List[Assignment]] !{} =
    let unlisted <- all_interpreted(m, premises)
    case unlisted
        D.Some(p) =>
            return D.Err(p)
        D.None =>
            let needed <- sequence_reads(premises)
            let found <- inputs_problem(m, needed, inputs)
            case found
                D.Some(p) =>
                    return D.Err(p)
                D.None =>
                    let hs <- D.fold_left[Formula, D.List[Assignment]](next, inputs, premises)
                    return D.Ok(hs)
where
    define next(hs : D.List[Assignment], a : Formula) : D.List[Assignment] !{} =
        run_all(m, a, hs)

#! The variables of a judgment, the conclusion's first.
export define judgment_variables(premises : D.List[Formula], conclusion : Formula) : D.List[String] !{} =
    let start <- variables(conclusion, D.Nil)
    D.fold_left[Formula, D.List[String]](collect, start, premises)
where
    define collect(acc : D.List[String], x : Formula) : D.List[String] !{} =
        variables(x, acc)
```

## Tests

The tests use a model over $\{0, 1\}$ in which $P$ holds of $0$ only. The first test checks that `formula_eq` equates $\exists x\, Px$ with itself and distinguishes $P(x)$ from $P(x, y)$, which covers two cases of the definition and not the others.

The second test checks three counts. From the empty assignment, $\exists x\, Px$ resets $x$ to each entity and keeps the one output in which $x$ is $0$. The sequence $\exists x\, Px ; Px$ passes that output to $Px$ and so also has one output. And `all_assignments` returns four assignments for two variables over a domain of two entities.

The third, fourth and fifth tests check the problems that the operations report. In the third test, $\neg R(x)$ from the empty assignment gives `Uninterpreted("R")`, since the model does not list $R$. In the fourth, $\neg Px$, $Px \rightarrow \exists x\, Px$ and the sequence $Px ; \exists x\, Px$ give `Unassigned("x")` from the empty assignment, as does `continue_all` of $\neg Px$ when the second of two inputs is empty. In contrast, $\exists x\, Px \wedge Px$ and $\exists x\, Px \rightarrow Px$ have one output each, since the quantifier binds $x$ before $Px$ reads it, and $\forall x\, Px$ from the empty input is `Ok(false)`. In the fifth test, a model that lists the tuple $(5)$ for $P$ over a domain of two entities gives `OutsideDomain("P", 5)` from both `interpreted` and `outputs`, and an input that assigns $2$ to $x$ gives `UnknownEntity("x", 2)`.

The third, fourth and fifth tests check the problems that the operations report. In the third test, $\neg R(x)$ from the empty assignment gives `Uninterpreted("R")`, since the model does not list $R$. In the fourth, $\neg Px$, $Px \rightarrow \exists x\, Px$ and the sequence $Px ; \exists x\, Px$ give `Unassigned("x")` from the empty assignment, as does `continue_all` of $\neg Px$ when the second of two inputs is empty. In contrast, $\exists x\, Px \wedge Px$ and $\exists x\, Px \rightarrow Px$ have one output each, since the quantifier binds $x$ before $Px$ reads it, and $\forall x\, Px$ from the empty input is `Ok(false)`. In the fifth test, a model that lists the tuple $(5)$ for $P$ over a domain of two entities gives `OutsideDomain("P", 5)` from both `interpreted` and `outputs`, and an input that assigns $2$ to $x$ gives `UnknownEntity("x", 2)`.

The sixth test checks two clauses at their second argument. $\exists x\, Px \rightarrow \neg Px$ has no output from the empty assignment, since $\neg Px$ fails at the one output of the antecedent, which assigns $0$ to $x$. And `interpreted` reports `Uninterpreted("R")` for $Px \wedge R(x)$, the problem of its right conjunct.

```qvr
define one_place() : Structure !{} =
    return Domain(2, D.Cons(("P", D.Cons(D.Cons(0, D.Nil), D.Nil)), D.Nil))

define equality() : Bool !{} =
    let a = Pred("P", More("x", NoVars))
    let b = Pred("P", More("x", More("y", NoVars)))
    let same <- formula_eq(Exists("x", a), Exists("x", a))
    let different <- formula_eq(a, b)
    return same && not different

define count(r : D.Result[Problem, D.List[Assignment]]) : Int !{} =
    case r
        D.Ok(hs) =>
            D.length[Assignment](hs)
        D.Err(_) =>
            return -1

define processing() : Bool !{} =
    let m <- one_place()
    let p = Pred("P", More("x", NoVars))
    let start = D.Cons(Assigned(D.Nil), D.Nil)
    let reset <- outputs(m, Exists("x", Pred("P", More("x", NoVars))), Assigned(D.Nil))
    let both <- sequence(D.Cons(Exists("x", p), D.Cons(p, D.Nil)), m, start)
    let gs <- all_assignments(D.Cons("x", D.Cons("y", D.Nil)), 2)
    let n <- D.length[Assignment](gs)
    let k <- count(reset)
    let j <- count(both)
    return k == 1 && j == 1 && n == 4

test "formulas are equal exactly when their structure is" =
    expect equality()

test "a sequence continues from the outputs of each premise" =
    expect processing()

define problem(r : D.Result[Problem, D.List[Assignment]]) : D.Option[Problem] !{} =
    case r
        D.Ok(_) =>
            return D.None
        D.Err(p) =>
            return D.Some(p)

define px() : Formula !{} =
    return Pred("P", More("x", NoVars))

define unlisted_negated() : Bool !{} =
    let m <- one_place()
    let r <- outputs(m, Not(Pred("R", More("x", NoVars))), Assigned(D.Nil))
    let found <- problem(r)
    case found
        D.Some(Uninterpreted("R")) =>
            return true
        _ =>
            return false

define negated_unassigned() : Bool !{} =
    let m <- one_place()
    let p <- px()
    let r <- outputs(m, Not(p), Assigned(D.Nil))
    let found <- problem(r)
    case found
        D.Some(Unassigned("x")) =>
            return true
        _ =>
            return false

define bound_then_read() : Int !{} =
    let m <- one_place()
    let p <- px()
    let r <- outputs(m, And(Exists("x", p), p), Assigned(D.Nil))
    count(r)

define bound_in_antecedent() : Int !{} =
    let m <- one_place()
    let p <- px()
    let r <- outputs(m, Implies(Exists("x", p), p), Assigned(D.Nil))
    count(r)

define read_in_antecedent() : Bool !{} =
    let m <- one_place()
    let p <- px()
    let r <- outputs(m, Implies(p, Exists("x", p)), Assigned(D.Nil))
    let found <- problem(r)
    case found
        D.Some(Unassigned("x")) =>
            return true
        _ =>
            return false

define read_before_later_binding() : Bool !{} =
    let m <- one_place()
    let p <- px()
    let r <- sequence(D.Cons(p, D.Cons(Exists("x", p), D.Nil)), m, D.Cons(Assigned(D.Nil), D.Nil))
    let found <- problem(r)
    case found
        D.Some(Unassigned("x")) =>
            return true
        _ =>
            return false

define second_input_unassigned() : Bool !{} =
    let m <- one_place()
    let p <- px()
    let inputs = D.Cons(Assigned(D.Cons(("x", 1), D.Nil)), D.Cons(Assigned(D.Nil), D.Nil))
    let r <- continue_all(m, Not(p), inputs)
    let found <- problem(r)
    case found
        D.Some(Unassigned("x")) =>
            return true
        _ =>
            return false

define universal_from_empty() : Bool !{} =
    let m <- one_place()
    let p <- px()
    let found <- every_continues(m, Forall("x", p), D.Cons(Assigned(D.Nil), D.Nil))
    case found
        D.Ok(false) =>
            return true
        _ =>
            return false

define stray_model() : Structure !{} =
    return Domain(2, D.Cons(("P", D.Cons(D.Cons(5, D.Nil), D.Nil)), D.Nil))

define stray_listed() : Bool !{} =
    let m <- stray_model()
    let p <- px()
    let found <- interpreted(m, p)
    case found
        D.Some(OutsideDomain("P", 5)) =>
            return true
        _ =>
            return false

define stray_outputs() : Bool !{} =
    let m <- stray_model()
    let p <- px()
    let r <- outputs(m, Not(p), Assigned(D.Cons(("x", 0), D.Nil)))
    let found <- problem(r)
    case found
        D.Some(OutsideDomain("P", 5)) =>
            return true
        _ =>
            return false

define stray_input() : Bool !{} =
    let m <- one_place()
    let p <- px()
    let r <- outputs(m, Not(p), Assigned(D.Cons(("x", 2), D.Nil)))
    let found <- problem(r)
    case found
        D.Some(UnknownEntity("x", 2)) =>
            return true
        _ =>
            return false

test "an unlisted predicate is a problem under negation" =
    expect unlisted_negated()

test "an input must assign the variables a formula reads before binding them" =
    expect negated_unassigned()
    expect bound_then_read() == 1
    expect bound_in_antecedent() == 1
    expect read_in_antecedent()
    expect read_before_later_binding()
    expect second_input_unassigned()
    expect universal_from_empty()

test "entities outside the domain are problems in a model and in an input" =
    expect stray_listed()
    expect stray_outputs()
    expect stray_input()

define consequent_fails() : Int !{} =
    let m <- one_place()
    let p <- px()
    let r <- outputs(m, Implies(Exists("x", p), Not(p)), Assigned(D.Nil))
    count(r)

define right_conjunct_unlisted() : Bool !{} =
    let m <- one_place()
    let p <- px()
    let found <- interpreted(m, And(p, Pred("R", More("x", NoVars))))
    case found
        D.Some(Uninterpreted("R")) =>
            return true
        _ =>
            return false

test "an implication and a problem check read their second argument" =
    expect consequent_fails() == 0
    expect right_conjunct_unlisted()

# From an input that assigns 1 to x, only the right disjunct of Px or not Px continues.
define right_disjunct_alone() : Int * Int !{} =
    let m <- one_place()
    let p <- px()
    let at_one = Assigned(D.Cons(("x", 1), D.Nil))
    let either <- outputs(m, Or(p, Not(p)), at_one)
    let neither <- outputs(m, Or(p, p), at_one)
    let e <- count(either)
    let n <- count(neither)
    return (e, n)

# A disjunction passes its input on unchanged: the reset of x inside the left disjunct does
# not reach the negation after it.
define disjunction_is_a_test() : Int !{} =
    let m <- one_place()
    let p <- px()
    let r <- outputs(m, And(Or(Exists("x", p), p), Not(p)), Assigned(D.Cons(("x", 1), D.Nil)))
    count(r)

# The variables a disjunction reads: each disjunct reads from the variables bound before the
# disjunction, and neither binds a variable after it.
define disjunction_scope() : Bool * Bool * Bool !{} =
    let m <- one_place()
    let p <- px()
    let start = Assigned(D.Nil)
    let left <- outputs(m, Or(p, Exists("x", p)), start)
    let right <- outputs(m, Or(Exists("x", p), p), start)
    let after <- outputs(m, And(Or(Exists("x", p), Exists("x", p)), p), start)
    let l <- unassigned_x(left)
    let r <- unassigned_x(right)
    let a <- unassigned_x(after)
    return (l, r, a)
where
    define unassigned_x(r : D.Result[Problem, D.List[Assignment]]) : Bool !{} =
        let found <- problem(r)
        case found
            D.Some(Unassigned("x")) =>
                return true
            _ =>
                return false

test "a disjunction is a test that continues when either disjunct does" =
    expect right_disjunct_alone() == (1, 0)
    expect disjunction_is_a_test() == 1
    expect disjunction_scope() == (true, true, true)

# The extension of a one-place predicate over the domain {0, 1}.
family Extension : Type deriving (Eq, Show)
    constructor NoneOf : Extension
    constructor OnlyZero : Extension
    constructor OnlyOne : Extension
    constructor BothOf : Extension

define tuples(e : Extension) : D.List[D.List[Int]] !{} =
    case e
        NoneOf =>
            return D.Nil
        OnlyZero =>
            return D.Cons(D.Cons(0, D.Nil), D.Nil)
        OnlyOne =>
            return D.Cons(D.Cons(1, D.Nil), D.Nil)
        BothOf =>
            return D.Cons(D.Cons(0, D.Nil), D.Cons(D.Cons(1, D.Nil), D.Nil))

define two_place(p : Extension, q : Extension) : Structure !{} =
    let ps <- tuples(p)
    let qs <- tuples(q)
    return Domain(2, D.Cons(("P", ps), D.Cons(("Q", qs), D.Nil)))

# Whether two formulas denote the same relation on the assignments of x and y: from every
# input, each output of one is an output of the other, read as the values of x and y.
define same_relation(m : Structure, a : Formula, b : Formula) : Bool !{} =
    let gs <- all_assignments(D.Cons("x", D.Cons("y", D.Nil)), 2)
    D.all[Assignment](same_from, gs)
where
    define key(h : Assignment) : D.List[Int] !{} =
        let Assigned(entries) = h
        let found <- read_all(entries, D.Cons("x", D.Cons("y", D.Nil)))
        case found
            D.Some(values) =>
                return values
            D.None =>
                return D.Nil
    define keys(r : D.Result[Problem, D.List[Assignment]]) : D.Option[D.List[D.List[Int]]] !{} =
        case r
            D.Ok(hs) =>
                let ks <- D.List.map[Assignment, D.List[Int]](key, hs)
                return D.Some(ks)
            D.Err(_) =>
                return D.None
    define within(xs : D.List[D.List[Int]], ys : D.List[D.List[Int]]) : Bool !{} =
        D.all[D.List[Int]](found_in, xs)
    where
        define found_in(x : D.List[Int]) : Bool !{} =
            D.member[D.List[Int]](same_ints, x, ys)
    define same_from(g : Assignment) : Bool !{} =
        let left <- outputs(m, a, g)
        let right <- outputs(m, b, g)
        let l <- keys(left)
        let r <- keys(right)
        case (l, r)
            (D.Some(xs), D.Some(ys)) =>
                let one <- within(xs, ys)
                let two <- within(ys, xs)
                return one && two
            _ =>
                return false

define qx() : Formula !{} =
    return Pred("Q", More("x", NoVars))

# The donkey equivalence: an existential in an antecedent binds into the consequent.
define donkey(p : Extension, q : Extension) : Bool !{} =
    let m <- two_place(p, q)
    let a <- px()
    let b <- qx()
    same_relation(m, Implies(Exists("x", a), b), Forall("x", Implies(a, b)))

# An existential binds past its scope into a later conjunct.
define binds_onward(p : Extension, q : Extension) : Bool !{} =
    let m <- two_place(p, q)
    let a <- px()
    let b <- qx()
    same_relation(m, And(Exists("x", a), b), Exists("x", And(a, b)))

property "an existential in an antecedent is a universal over the implication" forall (p : Extension, q : Extension) =
    expect donkey(p, q)

property "an existential binds into a later conjunct" forall (p : Extension, q : Extension) =
    expect binds_onward(p, q)

# Conjunction does not commute and double negation does not cancel, each at one structure.
define inequivalences() : Bool * Bool !{} =
    let m <- two_place(OnlyZero, OnlyOne)
    let a <- px()
    let b <- qx()
    let commutes <- same_relation(m, And(Exists("x", a), b), And(b, Exists("x", a)))
    let cancels <- same_relation(m, Not(Not(Exists("x", a))), Exists("x", a))
    return (commutes, cancels)

test "conjunction does not commute and double negation does not cancel" =
    expect inequivalences() == (false, false)
```

## References

- Groenendijk, J., & Stokhof, M. (1991). Dynamic predicate logic. *Linguistics and Philosophy*, 14(1), 39–100. [doi:10.1007/BF00628304](https://doi.org/10.1007/BF00628304)
