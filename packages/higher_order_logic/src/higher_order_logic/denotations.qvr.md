---
title: "Finite intensional models and denotations"
description: "Vocabularies, finite models with worlds and entities, the denotations of simply typed terms in them, and whether a denotation has a type."
---

What does a simply typed lambda term denote in a finite model with worlds and entities, and when may a model assign a given denotation to a constant of a given type? This module defines the models used by [`higher_order_logic`](../higher_order_logic.qvr.md). It has four parts: a signature for a vocabulary of typed constants, finite models, the evaluation of a term to its denotation, and the check that a denotation fits a type.

## Vocabularies and models

A module that implements `Vocabulary` gives three things: the type of each constant, in the form of a signature of `lambda_calculus`; the type of entities; and the type of propositions. Below, $e$ and $t$ stand for the last two.

A model `Finite(n, k, entries)` has $n$ worlds, numbered $0, \dots, n - 1$, a domain of entities $\{0, \dots, k - 1\}$, and a denotation for each constant it interprets. Lookup of a constant reads the first entry with its name. A denotation is one of the following.

- `Entity(e)` is an entity, which must satisfy $0 \le e < k$.
- `Proposition(xs)` is a proposition, given as the list of its truth values at the $n$ worlds.
- `Graph(rows)` is a function on entities, given by its graph, which lists its value at each entity in its domain.
- `Negate` is negation, `Connect(c)` is a binary connective (conjunction, disjunction or implication), `Connected(c, xs)` is a binary connective applied to its first argument, and `Quantify(q)` is a quantifier (universal or existential) over the entities.
- `Couple(x, y)` is a pair, `Point` is the unit, and `Closure(env, body)` is the closure of a lambda term over the denotations of its free variables. Closures arise only in evaluation, and a model may not give one to a constant.

Write $[\![p]\!]_w$ for the truth value of a proposition $p$ at a world $w$, with $1$ for truth and $0$ for falsity. The operations act world by world:

$$
[\![\neg p]\!]_w = 1 - [\![p]\!]_w, \qquad [\![p \wedge q]\!]_w = \min([\![p]\!]_w, [\![q]\!]_w), \qquad
[\![\forall f]\!]_w = \min_{e < k} [\![f(e)]\!]_w,
$$

and likewise for disjunction, implication and the existential quantifier, with material implication and with $\max$ in place of $\min$ for disjunction and the existential. The quantifiers range over entities only, so a model cannot give a constant the meaning of quantification over propositions or functions. With no entities, the universal quantifier returns the proposition that is true at every world and the existential the one that is true at none.

`Problem` lists the reasons for which a term has no denotation or a formula no value. `IllTyped` wraps a typing problem of `lambda_calculus`, and the remaining constructors each record one mismatch between a denotation and the use made of it.

```qvr
import std.data as D
import lambda_calculus as C

#! The constants and their types, the type of entities, and the type of
#! propositions.
export signature Vocabulary
    define constant_type(name : String) : D.Option[C.Lambda.Type] !{}
    define entity() : C.Lambda.Type !{}
    define proposition() : C.Lambda.Type !{}

#! The binary connectives a model may give a constant.
export family Connective : Type deriving (Eq, Show)
    constructor Conjunction : Connective
    constructor Disjunction : Connective
    constructor Implication : Connective

#! The quantifiers over the entities a model may give a constant.
export family Quantifier : Type deriving (Eq, Show)
    constructor Universal : Quantifier
    constructor Existential : Quantifier

#! What a term denotes in a model.
export family Denotation : Type
    constructor Entity : Int -> Denotation
    constructor Proposition : D.List[Bool] -> Denotation
    constructor Graph : D.List[Int * Denotation] -> Denotation
    constructor Negate : Denotation
    constructor Connect : Connective -> Denotation
    constructor Connected : Connective * D.List[Bool] -> Denotation
    constructor Quantify : Quantifier -> Denotation
    constructor Couple : Denotation * Denotation -> Denotation
    constructor Point : Denotation
    constructor Closure : D.List[Denotation] * C.Lambda.Term -> Denotation

#! A model: the number of worlds, the number of entities, and the
#! denotations of the constants it interprets.
export family Frame : Type
    constructor Finite : Int * Int * D.List[String * Denotation] -> Frame

#! Why a formula has no value in a model.
export family Problem : Type
    constructor IllTyped : C.Problem -> Problem
    constructor Uninterpreted : String -> Problem
    constructor OutsideDomain : Int -> Problem
    constructor WrongLength : Int -> Problem
    constructor NotAFunction : Problem
    constructor NotAnEntity : Problem
    constructor NotAProposition : Problem
    constructor NotAPair : Problem
    constructor Mistyped : String -> Problem
```

## Denotations

`denote(m, env, t)` computes the denotation of the term `t` in the model `m`, where `env` lists the denotations of the free variables of `t` by index. `apply(m, f, x)` applies a function denotation to an argument. Both are pure and return a `Problem` in place of a denotation when evaluation cannot proceed. A model need not give every constant a denotation of its type, and so each step checks the form of the denotation it receives: for instance, a variable without an entry in `env` gives `IllTyped(C.FreeVariable(i))`, an entity constant outside the domain gives `OutsideDomain`, a graph applied to an entity without a row gives `OutsideDomain`, and a non-function in function position gives `NotAFunction`.

Evaluation is call by value: an application evaluates the function and the argument before it applies one to the other, and an abstraction evaluates to a closure. Neither recursion is structural, since applying a closure evaluates the body of the closure, and so `denote` need not terminate on an arbitrary term or in an arbitrary environment. `Logic(V).value` in the root module calls `denote` only under two conditions: the term has the type of propositions under the vocabulary, and every constant it uses has a denotation of its declared type that contains no closure (see `fits` below).

The argument that evaluation terminates under these two conditions is as follows. Every closure that evaluation meets is then the closure of a subterm of the typed term over denotations of the right types, so evaluation by closures follows a reduction sequence of a typed term, and every typed term is strongly normalizing (Tait, [Intensional interpretations of functionals of finite type I](https://doi.org/10.2307/2271658), *Journal of Symbolic Logic* 32(2), 1967). The package does not check this argument mechanically. The tests check only that the two conditions refuse particular terms and closures whose evaluation would not terminate.

The operations of the model evaluate no terms of their own. A quantifier applies its argument to each of the $k$ entities, by a fold over the entities that stops at the first problem.

Three smaller exported operations have the following contracts. `lookup(entries, name)` returns the first denotation listed for `name`, if any. `pointwise(c, xs, ys)` combines two propositions world by world and, since it pairs the lists with `zip`, returns a list as long as the shorter argument when the lengths differ. `proposition_of(m, d)` returns the truth values of `d` when `d` is a proposition with one value for each world of `m`, `WrongLength` with the actual length when it is a proposition of another length, and `NotAProposition` otherwise.

```qvr
#! The denotation a model gives a constant, if any.
export define lookup(entries : D.List[String * Denotation], name : String) : D.Option[Denotation] !{} =
    D.lookup[String, Denotation](D.eq_string, name, entries)

define row(graph : D.List[Int * Denotation], e : Int) : D.Result[Problem, Denotation] !{} =
    let found <- D.lookup[Int, Denotation](D.eq_int, e, graph)
    D.option_to_result[Problem, Denotation](OutsideDomain(e), found)

#! Combine two propositions world by world.
export define pointwise(c : Connective, xs : D.List[Bool], ys : D.List[Bool]) : D.List[Bool] !{} =
    let pairs <- D.zip[Bool, Bool](xs, ys)
    D.List.map[Bool * Bool, Bool](combine, pairs)
where
    define combine(pair : Bool * Bool) : Bool !{} =
        let (x, y) = pair
        case c
            Conjunction =>
                return x && y
            Disjunction =>
                return x || y
            Implication =>
                return (not x) || y

define complement(xs : D.List[Bool]) : D.List[Bool] !{} =
    D.List.map[Bool, Bool](D.not_bool, xs)

#! The number of worlds of a model.
export define worlds_of(m : Frame) : Int !{} =
    let Finite(n, _, _) = m
    return n

#! The proposition a denotation is, if it is one with a value at every world.
export define proposition_of(m : Frame, d : Denotation) : D.Result[Problem, D.List[Bool]] !{} =
    case d
        Proposition(mask) =>
            let n <- worlds_of(m)
            let k <- D.length[Bool](mask)
            if k == n then
                return D.Ok(mask)
            else
                return D.Err(WrongLength(k))
        _ =>
            return D.Err(NotAProposition)

#! The denotation of a term, given the denotations of its free variables.
export define denote(m : Frame, env : D.List[Denotation], t : C.Lambda.Term) : D.Result[Problem, Denotation] !{} =
    let Finite(_, entities, entries) = m
    case t
        C.Lambda.Term.var(i) =>
            let found <- D.nth[Denotation](env, i)
            case found
                D.Some(d) =>
                    return D.Ok(d)
                D.None =>
                    return D.Err(IllTyped(C.FreeVariable(i)))
        C.Const(name) =>
            let found <- lookup(entries, name)
            case found
                D.None =>
                    return D.Err(Uninterpreted(name))
                D.Some(Entity(e)) =>
                    if e >= 0 && e < entities then
                        return D.Ok(Entity(e))
                    else
                        return D.Err(OutsideDomain(e))
                D.Some(d) =>
                    return D.Ok(d)
        C.Lam(_, body) =>
            return D.Ok(Closure(env, body))
        C.Star =>
            return D.Ok(Point)
        C.Pair(a, b) =>
            let x <- denote(m, env, a)
            let y <- denote(m, env, b)
            case (x, y)
                (D.Ok(p), D.Ok(q)) =>
                    return D.Ok(Couple(p, q))
                (D.Err(e), _) =>
                    return D.Err(e)
                (_, D.Err(e)) =>
                    return D.Err(e)
        C.Fst(p) =>
            let x <- denote(m, env, p)
            case x
                D.Ok(Couple(a, _)) =>
                    return D.Ok(a)
                D.Ok(_) =>
                    return D.Err(NotAPair)
                D.Err(e) =>
                    return D.Err(e)
        C.Snd(p) =>
            let x <- denote(m, env, p)
            case x
                D.Ok(Couple(_, b)) =>
                    return D.Ok(b)
                D.Ok(_) =>
                    return D.Err(NotAPair)
                D.Err(e) =>
                    return D.Err(e)
        C.App(f, a) =>
            let df <- denote(m, env, f)
            let da <- denote(m, env, a)
            case (df, da)
                (D.Ok(g), D.Ok(x)) =>
                    apply(m, g, x)
                (D.Err(e), _) =>
                    return D.Err(e)
                (_, D.Err(e)) =>
                    return D.Err(e)

#! Apply a function denotation to an argument.
export define apply(m : Frame, f : Denotation, x : Denotation) : D.Result[Problem, Denotation] !{} =
    case f
        Graph(rows) =>
            case x
                Entity(e) =>
                    row(rows, e)
                _ =>
                    return D.Err(NotAnEntity)
        Closure(env, body) =>
            denote(m, D.Cons(x, env), body)
        Negate =>
            let p <- proposition_of(m, x)
            case p
                D.Ok(mask) =>
                    let flipped <- complement(mask)
                    return D.Ok(Proposition(flipped))
                D.Err(e) =>
                    return D.Err(e)
        Connect(c) =>
            let p <- proposition_of(m, x)
            case p
                D.Ok(mask) =>
                    return D.Ok(Connected(c, mask))
                D.Err(e) =>
                    return D.Err(e)
        Connected(c, first) =>
            let p <- proposition_of(m, x)
            case p
                D.Ok(mask) =>
                    let zs <- pointwise(c, first, mask)
                    return D.Ok(Proposition(zs))
                D.Err(e) =>
                    return D.Err(e)
        Quantify(q) =>
            let Finite(n, k, _) = m
            case q
                Universal =>
                    let start <- D.replicate[Bool](n, true)
                    quantify(m, Conjunction, x, k, start)
                Existential =>
                    let start <- D.replicate[Bool](n, false)
                    quantify(m, Disjunction, x, k, start)
        _ =>
            return D.Err(NotAFunction)

# Combine the values of `f` at the entities 0, ..., k - 1 into `start`,
# stopping at the first that is not a proposition.
define quantify(m : Frame, op : Connective, f : Denotation, k : Int, start : D.List[Bool]) : D.Result[Problem, Denotation] !{} =
    let entities <- D.range(0, k)
    let combined <- D.fold_left[Int, D.Result[Problem, D.List[Bool]]](step, D.Ok(start), entities)
    case combined
        D.Ok(acc) =>
            return D.Ok(Proposition(acc))
        D.Err(problem) =>
            return D.Err(problem)
where
    define step(done : D.Result[Problem, D.List[Bool]], e : Int) : D.Result[Problem, D.List[Bool]] !{} =
        case done
            D.Err(_) =>
                return done
            D.Ok(acc) =>
                let r <- apply(m, f, Entity(e))
                case r
                    D.Ok(d) =>
                        let p <- proposition_of(m, d)
                        case p
                            D.Ok(mask) =>
                                let next <- pointwise(op, acc, mask)
                                return D.Ok(next)
                            D.Err(problem) =>
                                return D.Err(problem)
                    D.Err(problem) =>
                        return D.Err(problem)
```

## Denotations of their types

`fits(m, ent, prop, d, ty)` returns true when the denotation `d` may be assigned to a constant of type `ty` in the model `m`, where `ent` and `prop` are the types of entities and propositions. It proceeds by recursion on the denotation, and the following table gives the condition for each form, with $n$ worlds and $k$ entities.

| Denotation | Fits the type | Further condition |
|---|---|---|
| entity $d$ | $e$ | $0 \le d < k$ |
| proposition | $t$ | length $n$ |
| graph | $e \to B$ | exactly one row for each of the $k$ entities, and every row fits $B$ |
| negation | $t \to t$ | none |
| connective | $t \to t \to t$ | none |
| connective with its first argument | $t \to t$ | the argument has length $n$ |
| quantifier | $(e \to t) \to t$ | none |
| pair | a product type | each part fits the corresponding component |
| unit | the unit type | none |
| closure | no type | |

The table shows that a type determines the admissible forms narrowly: a function type whose argument is not $e$ admits only the logical operations at their own types. The domain and the rows of a graph are checked with `all` from the standard library.

`ill_fitting` in the root module finds the first constant of a term whose denotation does not fit its declared type. Thus a model that gives a quantifier to a constant of type $(t \to t) \to t$, or a closure to any constant, gives no value to a formula that uses that constant.

```qvr
define has_type(a : C.Lambda.Type, b : C.Lambda.Type) : Bool !{} =
    C.Lambda.Type.eq(a, b)

define in_range(e : Int, k : Int) : Bool !{} =
    return e >= 0 && e < k

# Every entity 0, ..., k - 1 has a row, and every row is an entity: with as
# many rows as entities, the domain is exactly the entities.
define exact_domain(rows : D.List[Int * Denotation], k : Int) : Bool !{} =
    let n <- D.length[Int * Denotation](rows)
    let keys <- D.all[Int * Denotation](keyed, rows)
    let entities <- D.range(0, k)
    let covered <- D.all[Int](has_row, entities)
    return n == k && keys && covered
where
    define keyed(entry : Int * Denotation) : Bool !{} =
        let (e, _) = entry
        in_range(e, k)
    define has_row(e : Int) : Bool !{} =
        let found <- row(rows, e)
        D.is_ok[Problem, Denotation](found)

#! Whether a denotation has a type, in a model, given the types of entities
#! and propositions.
export define fits(m : Frame, ent : C.Lambda.Type, prop : C.Lambda.Type, d : Denotation, ty : C.Lambda.Type) : Bool !{} =
    let Finite(n, k, _) = m
    let pp = C.Arrow(prop, prop)
    case d
        Entity(e) =>
            let ok <- has_type(ty, ent)
            let inside <- in_range(e, k)
            return ok && inside
        Proposition(mask) =>
            let ok <- has_type(ty, prop)
            let length <- D.length[Bool](mask)
            return ok && length == n
        Graph(rows) =>
            case ty
                C.Arrow(a, b) =>
                    let ok <- has_type(a, ent)
                    let domain <- exact_domain(rows, k)
                    let values <- D.all[Int * Denotation](row_fits, rows)
                    return ok && domain && values
                _ =>
                    return false
        Negate =>
            has_type(ty, pp)
        Connect(_) =>
            has_type(ty, C.Arrow(prop, pp))
        Connected(_, mask) =>
            let ok <- has_type(ty, pp)
            let length <- D.length[Bool](mask)
            return ok && length == n
        Quantify(_) =>
            has_type(ty, C.Arrow(C.Arrow(ent, prop), prop))
        Couple(x, y) =>
            case ty
                C.Product(a, b) =>
                    let left <- fits(m, ent, prop, x, a)
                    let right <- fits(m, ent, prop, y, b)
                    return left && right
                _ =>
                    return false
        Point =>
            has_type(ty, C.Unit)
        Closure(_, _) =>
            return false
where
    define row_fits(entry : Int * Denotation) : Bool !{} =
        let (_, x) = entry
        case ty
            C.Arrow(_, b) =>
                fits(m, ent, prop, x, b)
            _ =>
                return false
```

## Tests

The tests use a model with two worlds, two entities and no constants. The first test checks `pointwise` for each of the three connectives on one pair of propositions, with the implication taken in the direction that distinguishes it from its converse.

The second test applies both quantifiers to a graph with a row for each entity and checks the two resulting propositions. It also checks that the universal quantifier applied to a graph without a row for the second entity returns `OutsideDomain(1)`. The third test checks that the complete graph fits $e \to t$ and that the incomplete one does not.

```qvr
define tiny() : Frame !{} =
    return Finite(2, 2, D.Nil)

define world_by_world() : Bool !{} =
    let a = D.Cons(true, D.Cons(false, D.Nil))
    let b = D.Cons(true, D.Cons(true, D.Nil))
    let both <- pointwise(Conjunction, a, b)
    let either <- pointwise(Disjunction, a, b)
    let implied <- pointwise(Implication, b, a)
    let both_match <- D.List.eq[Bool](D.eq_bool, both, a)
    let either_matches <- D.List.eq[Bool](D.eq_bool, either, b)
    let implication_matches <- D.List.eq[Bool](D.eq_bool, implied, a)
    return both_match && either_matches && implication_matches

define quantified() : Bool !{} =
    let m <- tiny()
    let f = Graph(D.Cons((0, Proposition(D.Cons(true, D.Cons(false, D.Nil)))), D.Cons((1, Proposition(D.Cons(true, D.Cons(true, D.Nil)))), D.Nil)))
    let every <- apply(m, Quantify(Universal), f)
    let some <- apply(m, Quantify(Existential), f)
    let half = Graph(D.Cons((0, Proposition(D.Cons(true, D.Cons(false, D.Nil)))), D.Nil))
    let missing <- apply(m, Quantify(Universal), half)
    case (every, some, missing)
        (D.Ok(Proposition(xs)), D.Ok(Proposition(ys)), D.Err(OutsideDomain(1))) =>
            let universal_matches <- D.List.eq[Bool](D.eq_bool, xs, D.Cons(true, D.Cons(false, D.Nil)))
            let existential_matches <- D.List.eq[Bool](D.eq_bool, ys, D.Cons(true, D.Cons(true, D.Nil)))
            return universal_matches && existential_matches
        _ =>
            return false

define graphs_fit() : Bool !{} =
    let m <- tiny()
    let e = C.Base("e")
    let t = C.Base("t")
    let full = Graph(D.Cons((0, Proposition(D.Cons(true, D.Cons(false, D.Nil)))), D.Cons((1, Proposition(D.Cons(true, D.Cons(true, D.Nil)))), D.Nil)))
    let half = Graph(D.Cons((0, Proposition(D.Cons(true, D.Cons(false, D.Nil)))), D.Nil))
    let ok <- fits(m, e, t, full, C.Arrow(e, t))
    let short <- fits(m, e, t, half, C.Arrow(e, t))
    return ok && not short

test "connectives act world by world" =
    expect world_by_world()

test "a quantifier combines the values at every entity" =
    expect quantified()

test "a graph fits a function type only with a row for each entity" =
    expect graphs_fit()
```
