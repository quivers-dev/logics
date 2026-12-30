---
title: "Formulas and relations between assignments"
description: "The formulas and finite models of dynamic predicate logic, the relation between assignments each formula denotes, and the processing of a sequence of premises."
---

A formula of dynamic predicate logic relates an input assignment to the output assignments that it can produce. This module defines the formulas and models used by [`dynamic_logic`](../dynamic_logic.qvr.md) and computes, for a formula and an input, the list of outputs to which the formula relates that input. The semantics is that of [Groenendijk and Stokhof (1991, Definition 2)](https://doi.org/10.1007/BF00628304), restricted to finite domains and to the fragment without individual constants and identity. Their assignments are total, and ours are partial: an assignment lists entries for some variables only, a quantifier adds an entry for the variable it binds, and an atomic formula whose argument has no entry stops the evaluation with the problem `Unassigned`. The outputs are computed as a list, which may repeat an assignment.

## Formulas and models

The formulas are those of first-order logic without function symbols:

$$
A, B ::= P(x_1, \dots, x_n) \mid \neg A \mid A \wedge B \mid A \vee B \mid A \rightarrow B \mid \exists x\, A \mid \forall x\, A.
$$

A model `Domain(n, preds)` has the domain $\{0, \dots, n - 1\}$ and lists, for each predicate it interprets, the tuples of entities of which the predicate holds. We write $I(P)$ for the set of tuples listed for $P$. A formula that contains a predicate the model does not list, or a listed predicate one of whose tuples differs in length from the argument list, has no value in the model, and the constructors `Uninterpreted` and `WrongArity` of `Problem` record which of the two cases arose.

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
        NoVars : Vars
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
    constructor Domain : Int, D.List[String * D.List[D.List[Int]]] -> Structure

#! Entities for the variables of a judgment.
export family Assignment : Type
    constructor Assigned : D.List[String * Int] -> Assignment

#! Why a formula has no value in a model, or why an assignment is not an
#! input from which it can be evaluated.
export family Problem : Type deriving (Eq, Show)
    constructor Uninterpreted : String -> Problem
    constructor WrongArity : String, Int -> Problem
    # A predicate lists a tuple with an entity outside the domain.
    constructor OutsideDomain : String, Int -> Problem
    # An assignment gives a variable an entity outside the domain.
    constructor UnknownEntity : String, Int -> Problem
    # A formula reads a variable before binding it, and the input does not
    # assign it.
    constructor Unassigned : String -> Problem
```

`formula_eq(a, b)` is syntactic equality of formulas: it returns true when the two formulas have the same constructors, predicate names, argument lists, and bound variable names in the same positions, so it distinguishes formulas that differ only in the name of a bound variable. It is the structural equality of the syntax `Dynamic`.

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

We write $g[x]h$ when $h$ differs from $g$ at most in the value of $x$. The relation $[\![A]\!]$ that a formula denotes is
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

where $;$ is relational composition. Conjunction and the existential quantifier pass on their outputs. The other five forms are *tests* in the terminology of [Groenendijk and Stokhof (1991, Definition 11)](https://doi.org/10.1007/BF00628304): they relate an input only to itself.

`outputs(m, a, g)` returns, inside `D.Ok`, the list of the $h$ with $(g, h) \in [\![A]\!]$. An output appears once for each way of reaching it, so the list may contain repetitions. `continue_all(m, a, inputs)` concatenates the outputs of `a` from each input in order, and `every_continues(m, a, inputs)` is true when `a` has at least one output from every input. The private function `run` computes the relation as the derived fold of the formula, with one clause for each line of the display, using `fold_left` and `append` from the standard library. It returns `D.Err` with `Unassigned(x)` or `Uninterpreted(P)` at an atomic formula whose argument the input does not assign or whose predicate the model does not list.

The relation is computed from one input at a time and is not declared as a QVR relation over a fixed carrier of assignments. The variables and the domain are runtime data of a judgment and a model, and no finite carrier holds the relations that formulas denote once the repetitions that `outputs` reports are counted. Take the test $\neg(P(x) \wedge \neg P(x))$ in a model with two entities that interprets $P$, which every input that assigns $x$ passes. Under one existential quantifier over $x$ it has two outputs, and each further quantifier over $x$ doubles them, since each choice of an earlier value leads to both choices of the next.

Under $n$ such quantifiers there are $2^n$ outputs, of which only two are distinct as assignments. The formulas thus denote infinitely many relations with multiplicities in this one model, and the last test of this module checks the counts 2, 4, and 8 for one, two, and three quantifiers.

The displayed semantics presupposes three conditions, and the three operations check them before they run. First, `m` must interpret `a`, in the sense that `interpreted(m, a)` is `D.None`. Second, every entity that an input assigns must belong to the domain. Third, an input must assign every variable that `a` reads before binding it.

When a condition fails, each operation returns `D.Err` with the first problem: the problem that `interpreted` reports, `UnknownEntity(x, d)` for an input that assigns the entity $d$ outside the domain to $x$, or `Unassigned(x)`. Since `run` returns the problem of such an atomic formula, a negation above it returns that problem and not an output. The existential and universal cases extend an assignment that has no entry for the bound variable.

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

# Whether the predicate `name` holds of the entities that `g` assigns to `args`: Unassigned for
# the first argument `g` does not assign, Uninterpreted when `m` lists no extension for `name`.
define holds_of(m : Structure, name : String, args : D.List[String], g : Assignment) : D.Result[Problem, Bool] !{} =
    let Domain(_, preds) = m
    let values <- D.fold_left[String, D.Result[Problem, D.List[Int]]](read, D.Ok(D.Nil), args)
    case values
        D.Err(p) =>
            return D.Err(p)
        D.Ok(ds) =>
            let found <- extension(preds, name)
            case found
                D.Some(ts) =>
                    let member <- D.member[D.List[Int]](same_ints, ds, ts)
                    return D.Ok(member)
                D.None =>
                    return D.Err(Uninterpreted(name))
where
    define read(acc : D.Result[Problem, D.List[Int]], x : String) : D.Result[Problem, D.List[Int]] !{} =
        case acc
            D.Err(p) =>
                return D.Err(p)
            D.Ok(ds) =>
                let Assigned(entries) = g
                let found <- get(entries, x)
                case found
                    D.Some(d) =>
                        let more <- D.append[Int](ds, D.Cons(d, D.Nil))
                        return D.Ok(more)
                    D.None =>
                        return D.Err(Unassigned(x))

#! A relation between assignments, as the outputs it relates an input to, or the problem that
#! stops it.
family Relation : Type = Assignment -> D.Result[Problem, D.List[Assignment]] !{}

# The outputs of `r` from each of `hs`, in order, or the first problem.
define each_then(r : Relation, hs : D.List[Assignment]) : D.Result[Problem, D.List[Assignment]] !{} =
    D.fold_left[Assignment, D.Result[Problem, D.List[Assignment]]](step, D.Ok(D.Nil), hs)
where
    define step(acc : D.Result[Problem, D.List[Assignment]], h : Assignment) : D.Result[Problem, D.List[Assignment]] !{} =
        case acc
            D.Err(p) =>
                return D.Err(p)
            D.Ok(done) =>
                let more <- r(h)
                case more
                    D.Ok(ks) =>
                        let joined <- D.append[Assignment](done, ks)
                        return D.Ok(joined)
                    D.Err(p) =>
                        return D.Err(p)

# Whether `r` has an output from `h`, or the problem that stops it.
define continues(r : Relation, h : Assignment) : D.Result[Problem, Bool] !{} =
    let outs <- r(h)
    case outs
        D.Ok(ks) =>
            let none <- is_empty(ks)
            return D.Ok(not none)
        D.Err(p) =>
            return D.Err(p)

# Whether `r` has an output from every one of `hs`, or the first problem.
define all_continue(r : Relation, hs : D.List[Assignment]) : D.Result[Problem, Bool] !{} =
    D.fold_left[Assignment, D.Result[Problem, Bool]](step, D.Ok(true), hs)
where
    define step(acc : D.Result[Problem, Bool], h : Assignment) : D.Result[Problem, Bool] !{} =
        case acc
            D.Err(p) =>
                return D.Err(p)
            D.Ok(so_far) =>
                let here <- continues(r, h)
                case here
                    D.Ok(ok) =>
                        return D.Ok(so_far && ok)
                    D.Err(p) =>
                        return D.Err(p)

# The relation that `a` denotes in `m`, as the derived fold of the formula with one clause of the
# semantics for each connective. An atomic formula whose predicate `m` does not list, or whose
# argument the input leaves unassigned, stops the relation with that problem.
define run(m : Structure, a : Formula, g : Assignment) : D.Result[Problem, D.List[Assignment]] !{} =
    let r <- Dynamic.Formula.fold[Relation](atomic, negation, conjunction, disjunction, implication, existential, universal, a)
    r(g)
where
    define test_only(ok : D.Result[Problem, Bool], h : Assignment) : D.Result[Problem, D.List[Assignment]] !{} =
        case ok
            D.Ok(yes) =>
                if yes then
                    return D.Ok(D.Cons(h, D.Nil))
                else
                    return D.Ok(D.Nil)
            D.Err(p) =>
                return D.Err(p)
    define atomic(name : String, vars : Vars) : Relation !{} =
        let args <- names(vars)
        atomic_listed(name, args)
    define atomic_listed(name : String, args : D.List[String]) : Relation !{} =
        return check
    where
        define check(h : Assignment) : D.Result[Problem, D.List[Assignment]] !{} =
            let ok <- holds_of(m, name, args, h)
            test_only(ok, h)
    define negation(x : Relation) : Relation !{} =
        return check
    where
        define check(h : Assignment) : D.Result[Problem, D.List[Assignment]] !{} =
            let ok <- continues(x, h)
            case ok
                D.Ok(yes) =>
                    test_only(D.Ok(not yes), h)
                D.Err(p) =>
                    return D.Err(p)
    define conjunction(x : Relation, y : Relation) : Relation !{} =
        return compose
    where
        define compose(h : Assignment) : D.Result[Problem, D.List[Assignment]] !{} =
            let middle <- x(h)
            case middle
                D.Ok(ks) =>
                    each_then(y, ks)
                D.Err(p) =>
                    return D.Err(p)
    define disjunction(x : Relation, y : Relation) : Relation !{} =
        return check
    where
        define check(h : Assignment) : D.Result[Problem, D.List[Assignment]] !{} =
            let left <- continues(x, h)
            let right <- continues(y, h)
            case (left, right)
                (D.Ok(l), D.Ok(r)) =>
                    test_only(D.Ok(l || r), h)
                (D.Err(p), _) =>
                    return D.Err(p)
                (D.Ok(_), D.Err(p)) =>
                    return D.Err(p)
    define implication(x : Relation, y : Relation) : Relation !{} =
        return check
    where
        define check(h : Assignment) : D.Result[Problem, D.List[Assignment]] !{} =
            let middle <- x(h)
            case middle
                D.Ok(ks) =>
                    let ok <- all_continue(y, ks)
                    test_only(ok, h)
                D.Err(p) =>
                    return D.Err(p)
    define existential(v : String, x : Relation) : Relation !{} =
        return reset_then
    where
        define reset_then(h : Assignment) : D.Result[Problem, D.List[Assignment]] !{} =
            let Domain(size, _) = m
            let ks <- resets(h, v, size)
            each_then(x, ks)
    define universal(v : String, x : Relation) : Relation !{} =
        return check
    where
        define check(h : Assignment) : D.Result[Problem, D.List[Assignment]] !{} =
            let Domain(size, _) = m
            let ks <- resets(h, v, size)
            let ok <- all_continue(x, ks)
            test_only(ok, h)

# The outputs of `a` from each of the inputs, in order, or the first problem.
define run_all(m : Structure, a : Formula, inputs : D.List[Assignment]) : D.Result[Problem, D.List[Assignment]] !{} =
    each_then(from, inputs)
where
    define from(h : Assignment) : D.Result[Problem, D.List[Assignment]] !{} =
        run(m, a, h)

# Whether `a` has an output from every input, or the first problem.
define run_every(m : Structure, a : Formula, inputs : D.List[Assignment]) : D.Result[Problem, Bool] !{} =
    all_continue(from, inputs)
where
    define from(h : Assignment) : D.Result[Problem, D.List[Assignment]] !{} =
        run(m, a, h)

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
            run(m, a, g)

#! The outputs of `a` from each of the inputs, in order, or the first problem
#! as for `outputs`.
export define continue_all(m : Structure, a : Formula, inputs : D.List[Assignment]) : D.Result[Problem, D.List[Assignment]] !{} =
    let found <- problem_of(m, a, inputs)
    case found
        D.Some(p) =>
            return D.Err(p)
        D.None =>
            run_all(m, a, inputs)

#! Whether `a` has an output from every input, or the first problem as for
#! `outputs`.
export define every_continues(m : Structure, a : Formula, inputs : D.List[Assignment]) : D.Result[Problem, Bool] !{} =
    let found <- problem_of(m, a, inputs)
    case found
        D.Some(p) =>
            return D.Err(p)
        D.None =>
            run_every(m, a, inputs)

define resets(g : Assignment, v : String, size : Int) : D.List[Assignment] !{} =
    let entities <- D.range(0, size)
    D.List.map[Int, Assignment](reset, entities)
where
    define reset(d : Int) : Assignment !{} =
        let Assigned(entries) = g
        let changed <- set(entries, v, d)
        return Assigned(changed)
```

## Variables, assignments, and sequences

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
                    D.fold_left[Formula, D.Result[Problem, D.List[Assignment]]](next, D.Ok(inputs), premises)
where
    define next(acc : D.Result[Problem, D.List[Assignment]], a : Formula) : D.Result[Problem, D.List[Assignment]] !{} =
        case acc
            D.Ok(hs) =>
                run_all(m, a, hs)
            D.Err(p) =>
                return D.Err(p)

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

Three tests check the problems that the exported operations report. In the test of an unlisted predicate, $\neg R(x)$ from the empty assignment gives `Uninterpreted("R")`, since the model does not list $R$. In the test of unassigned variables, $\neg Px$, $Px \rightarrow \exists x\, Px$, and the sequence $Px ; \exists x\, Px$ give `Unassigned("x")` from the empty assignment, as does `continue_all` of $\neg Px$ when the second of two inputs is empty. In contrast, $\exists x\, Px \wedge Px$ and $\exists x\, Px \rightarrow Px$ have one output each, since the quantifier binds $x$ before $Px$ reads it, and $\forall x\, Px$ from the empty input is `Ok(false)`.

In the test of entities outside the domain, a model that lists the tuple $(5)$ for $P$ over a domain of two entities gives `OutsideDomain("P", 5)` from both `interpreted` and `outputs`, and an input that assigns $2$ to $x$ gives `UnknownEntity("x", 2)`.

A further test calls the private relation `run` without the checks of the exported operations. It expects `Unassigned("x")` for $Px$ and for $\neg Px$ from the empty assignment, and `Uninterpreted("Q")` for $Qx$ alone, under an existential quantifier after $Px$, as the right disjunct of $Px \vee Qx$, and as the consequent of $\exists x\, Px \rightarrow Qx$.

The next test checks two clauses at their second argument. $\exists x\, Px \rightarrow \neg Px$ has no output from the empty assignment, since $\neg Px$ fails at the one output of the antecedent, which assigns $0$ to $x$. And `interpreted` reports `Uninterpreted("R")` for $Px \wedge R(x)$, the problem of its right conjunct.

The test of disjunction checks three observations. From an input that assigns $1$ to $x$, $Px \vee \neg Px$ has one output and $Px \vee Px$ has none, so the right disjunct alone can continue. The conjunction $(\exists x\, Px \vee Px) \wedge \neg Px$ has one output from that input, since a disjunction passes its input on unchanged and the reset of $x$ inside it does not reach the negation. And from the empty assignment, $Px \vee \exists x\, Px$, $\exists x\, Px \vee Px$, and $(\exists x\, Px \vee \exists x\, Px) \wedge Px$ each give `Unassigned("x")`, since neither disjunct binds a variable for the other or for what follows the disjunction.

The two properties range over the 16 pairs of extensions of $P$ and $Q$ over $\{0, 1\}$, and they compare two formulas by the values of $x$ and $y$ in their outputs from every input. The first checks in these models that $\exists x\, Px \rightarrow Qx$ and $\forall x\, (Px \rightarrow Qx)$ denote the same relation, an instance of the equivalence that [Groenendijk and Stokhof (1991, Section 3.4)](https://doi.org/10.1007/BF00628304) give for donkey anaphora. The second checks that $\exists x\, Px \wedge Qx$ and $\exists x\, (Px \wedge Qx)$ do, an instance of the first of their facts on quantifiers and connectives in the same section. The last test checks two inequivalences in the model where $P$ holds of $0$ only and $Q$ of $1$ only: $\exists x\, Px \wedge Qx$ differs from $Qx \wedge \exists x\, Px$, and $\neg\neg\exists x\, Px$ differs from $\exists x\, Px$.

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

# The relation itself, without the checks of the exported operations, stops at an atomic formula
# with an unassigned argument or an unlisted predicate, under every connective that reaches it,
# and an output of a formula with an unassigned argument is not read as a value.
define run_problems() : Bool * Bool * Bool * Bool * Bool * Bool !{} =
    let m <- one_place()
    let p <- px()
    let q = Pred("Q", More("x", NoVars))
    let empty = Assigned(D.Nil)
    let zero = Assigned(D.Cons(("x", 0), D.Nil))
    let one <- run(m, p, empty)
    let two <- run(m, q, zero)
    let three <- run(m, Not(p), empty)
    let four <- run(m, Exists("x", And(p, q)), empty)
    let five <- run(m, Or(p, q), zero)
    let six <- run(m, Implies(Exists("x", p), q), empty)
    let a <- is_problem(one, Unassigned("x"))
    let b <- is_problem(two, Uninterpreted("Q"))
    let c <- is_problem(three, Unassigned("x"))
    let d <- is_problem(four, Uninterpreted("Q"))
    let e <- is_problem(five, Uninterpreted("Q"))
    let f <- is_problem(six, Uninterpreted("Q"))
    return (a, b, c, d, e, f)
where
    define is_problem(r : D.Result[Problem, D.List[Assignment]], expected : Problem) : Bool !{} =
        case r
            D.Err(found) =>
                return found == expected
            D.Ok(_) =>
                return false

test "the relation stops at an unassigned argument or an unlisted predicate" =
    expect run_problems() == (true, true, true, true, true, true)

# An implication binds nothing for what follows it: in (∃x.Px → Px) ∧ Px the last Px reads x
# unbound, and the implication alone leaves the bound variables as they were.
define implication_scope() : D.List[String] * D.List[String] !{} =
    let p <- px()
    let test = Implies(Exists("x", p), p)
    let read <- reads(And(test, p), D.Nil)
    let bound <- binding(test, D.Nil)
    return (read, bound)

define implication_scope_expected() : D.List[String] * D.List[String] !{} =
    let empty : D.List[String] = D.Nil
    return (D.Cons("x", D.Nil), empty)

test "an implication binds no variable for the formulas after it" =
    expect implication_scope() == implication_scope_expected()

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
# input, each output of one is an output of the other, read as the values of x and y. A formula
# with a problem from an input, or with an output that leaves x or y unassigned, denotes no such
# relation, and the two are then not the same.
define same_relation(m : Structure, a : Formula, b : Formula) : Bool !{} =
    let gs <- all_assignments(D.Cons("x", D.Cons("y", D.Nil)), 2)
    D.all[Assignment](same_from, gs)
where
    # The values of x and y in each output, or None when an output leaves one unassigned or the
    # formula has a problem from this input.
    define keys(r : D.Result[Problem, D.List[Assignment]]) : D.Option[D.List[D.List[Int]]] !{} =
        case r
            D.Ok(hs) =>
                D.fold_left[Assignment, D.Option[D.List[D.List[Int]]]](add, D.Some(D.Nil), hs)
            D.Err(_) =>
                return D.None
    where
        define add(acc : D.Option[D.List[D.List[Int]]], h : Assignment) : D.Option[D.List[D.List[Int]]] !{} =
            case acc
                D.None =>
                    return D.None
                D.Some(ks) =>
                    let Assigned(entries) = h
                    let found <- read_all(entries, D.Cons("x", D.Cons("y", D.Nil)))
                    case found
                        D.Some(values) =>
                            let more <- D.append[D.List[Int]](ks, D.Cons(values, D.Nil))
                            return D.Some(more)
                        D.None =>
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
            (D.None, _) =>
                return false
            (D.Some(_), D.None) =>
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

# Each further existential over the same variable doubles the outputs in a two-entity model, so
# the relations that formulas denote in one finite model, with outputs counted, are infinitely many.
define repeated_resets() : Int * Int * Int !{} =
    let m <- one_place()
    let p <- px()
    let t = Not(And(p, Not(p)))
    let one <- outputs(m, Exists("x", t), Assigned(D.Nil))
    let two <- outputs(m, Exists("x", Exists("x", t)), Assigned(D.Nil))
    let three <- outputs(m, Exists("x", Exists("x", Exists("x", t))), Assigned(D.Nil))
    let a <- count(one)
    let b <- count(two)
    let c <- count(three)
    return (a, b, c)

test "each existential over the same variable doubles the outputs" =
    expect repeated_resets() == (2, 4, 8)
```

## References

- Groenendijk, J., & Stokhof, M. (1991). Dynamic predicate logic. *Linguistics and Philosophy*, 14(1), 39–100. [doi:10.1007/BF00628304](https://doi.org/10.1007/BF00628304)
