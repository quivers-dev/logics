---
title: "Finite intensional models and denotations"
description: "The denotations of simply typed terms in finite models with worlds and entities, and whether a denotation has a type."
---

A model gives denotations to constants, and the denotation of a simply typed lambda term has to be computed from them. A model may list any denotation under any name, though, and so evaluation can fail, or fail to terminate, unless the denotation of each constant fits the type that the vocabulary declares for it. This module defines the evaluation of a term to its denotation in a finite model with worlds and entities and the check that a denotation fits a type, both of which [`higher_order_logic`](../higher_order_logic.qvr.md) uses.

The signature for a vocabulary of typed constants and the finite models are defined in [`higher_order_logic.models`](models.qvr.md). The block below imports that module and exports it again, so that a client of this module also has those definitions.

```qvr
import std.data as D
import lambda_calculus as C
export import higher_order_logic.models
import higher_order_logic.models as Models
open Models
```

## Denotations

`denote(m, env, t)` computes the denotation of the term `t` in the model `m`, where `env` lists the denotations of the free variables of `t` by index. `apply(m, f, x)` applies a function denotation to an argument. Both are pure, and both return a `Problem` in place of a denotation when evaluation cannot proceed.

A model need not give every constant a denotation of its type, and so each step checks the form of the denotation it receives. For instance, a variable without an entry in `env` gives `IllTyped(C.FreeVariable(i))`, an entity constant outside the domain gives `OutsideDomain`, a graph applied to an entity without a row gives `OutsideDomain`, and a non-function in function position gives `NotAFunction`. Likewise, a constant without an entry in the model gives `Uninterpreted`, a graph applied to a denotation that is not an entity gives `NotAnEntity`, and a projection of a denotation that is not a pair gives `NotAPair`.

Evaluation is call by value: an application evaluates the function and the argument before it applies one to the other, and an abstraction evaluates to a closure. `denote` is a fold over the term, but `apply` calls it again on the body of a closure, which is not a part of the term being applied. The recursion through `apply` is thus not structural, and `denote` need not terminate on an arbitrary term or in an arbitrary environment.

`Logic(V).value` in the root module calls `denote` only under two conditions: (i) the term has the type of propositions under the vocabulary; and (ii) every constant it uses has a denotation of its declared type that contains no closure (see `fits` below).

The argument that evaluation terminates under these two conditions is our own. Every closure that evaluation then meets is the closure of a subterm of the typed term over denotations of the right types, so evaluation by closures follows a reduction sequence of a typed term. Every typed term of the calculus with products is strongly normalizing ([Girard, Lafont, and Taylor, 1989, §6.3.3](https://www.paultaylor.eu/stable/prot.pdf)), by the reducibility method that originates with [Tait (1967)](https://doi.org/10.2307/2271658). The cited result concerns terms without constants over atomic, product, and arrow types, and its extension to the typed constants and the unit type of `lambda_calculus` is a step that we add.

The denotations of the constants compute when they are applied, and each returns a result without further evaluation when its arguments are values of the right form. A graph returns its row for an entity, and negation and the connectives combine propositions world by world, so none of these evaluates a term.

A quantifier is the one operation of the model that may evaluate a closure, since its argument may be the closure of a typed subterm of type $e \to t$. It applies its argument to each of the $k$ entities in turn, by a fold over the entities that keeps the first problem it meets, and each of the $k$ applications evaluates the body of a typed term at an entity. The unit has no operation that takes it apart, so it adds no step of evaluation.

The package does not check this argument mechanically. The tests of [`higher_order_logic`](../higher_order_logic.qvr.md) check that (i) typing refuses the self-application and a quantifier over a body that is not a proposition before evaluation begins; (ii) `fits` refuses a closure whose evaluation would not terminate as the denotation of a constant; and (iii) the quantifier evaluates a closure that reaches it through a beta redex and one nested inside another quantifier.

The module exports four further operations. `lookup(entries, name)` returns the first denotation listed for `name`, if any, and `worlds_of(m)` returns the number of worlds of `m`. `pointwise(c, xs, ys)` combines two propositions world by world and returns the result inside `D.Ok` when the two lists have the same length. Otherwise it returns `WrongLength(j)`, for $j$ the length of the second argument, and `apply` and the private `quantify` pass this problem on.

`proposition_of(m, d)` returns the truth values of `d` when `d` is a proposition with one value for each world of `m`, `WrongLength` with the actual length when it is a proposition of another length, and `NotAProposition` otherwise. Negation and the connectives read their arguments through it, and a quantifier reads through it the value of its argument at each entity, and so each of them refuses a denotation that is not a proposition over the worlds of `m`.

The block below defines these operations, with `denote`, `apply`, and the private `quantify` after the smaller ones.

```qvr
#! The denotation a model gives a constant, if any.
export define lookup(entries : D.List[String * Denotation], name : String) : D.Option[Denotation] !{} =
    D.lookup[String, Denotation](D.eq_string, name, entries)

define row(graph : D.List[Int * Denotation], e : Int) : D.Result[Problem, Denotation] !{} =
    let found <- D.lookup[Int, Denotation](D.eq_int, e, graph)
    D.option_to_result[Problem, Denotation](OutsideDomain(e), found)

#! Combine two propositions world by world, or `WrongLength` with the length
#! of the second when the two lengths differ.
export define pointwise(c : Connective, xs : D.List[Bool], ys : D.List[Bool]) : D.Result[Problem, D.List[Bool]] !{} =
    let i <- D.length[Bool](xs)
    let j <- D.length[Bool](ys)
    if i == j then
        let pairs <- D.zip[Bool, Bool](xs, ys)
        let zs <- D.List.map[Bool * Bool, Bool](combine, pairs)
        return D.Ok(zs)
    else
        return D.Err(WrongLength(j))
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

# The denotation of a term in each environment.
family Evaluator : Type = D.List[Denotation] -> D.Result[Problem, Denotation] !{}

# A term beside its denotation in each environment, since a closure keeps the body of its abstraction.
family Evaluation : Type = C.Lambda.Term * Evaluator

#! The denotation of a term, given the denotations of its free variables.
export define denote(m : Frame, env : D.List[Denotation], t : C.Lambda.Term) : D.Result[Problem, Denotation] !{} =
    let (_, value) <- C.Lambda.Term.fold[Evaluation](constant, abstraction, application, pair, first, second, star, variable, t)
    value(env)
where
    define variable(i : Int) : Evaluation !{} =
        return (C.Lambda.Term.var(i), at)
    where
        define at(g : D.List[Denotation]) : D.Result[Problem, Denotation] !{} =
            let found <- D.nth[Denotation](g, i)
            D.option_to_result[Problem, Denotation](IllTyped(C.FreeVariable(i)), found)
    define constant(name : String) : Evaluation !{} =
        return (C.Const(name), at)
    where
        define at(g : D.List[Denotation]) : D.Result[Problem, Denotation] !{} =
            let Finite(_, entities, entries) = m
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
    define star() : Evaluation !{} =
        return (C.Star, at)
    where
        define at(g : D.List[Denotation]) : D.Result[Problem, Denotation] !{} =
            return D.Ok(Point)
    define abstraction(a : C.Lambda.Annotation, body : Evaluation) : Evaluation !{} =
        let (inner, _) = body
        return (C.Lam(a, inner), at)
    where
        define at(g : D.List[Denotation]) : D.Result[Problem, Denotation] !{} =
            let (inner, _) = body
            return D.Ok(Closure(g, inner))
    define application(f : Evaluation, a : Evaluation) : Evaluation !{} =
        let (function, _) = f
        let (argument, _) = a
        return (C.App(function, argument), at)
    where
        define at(g : D.List[Denotation]) : D.Result[Problem, Denotation] !{} =
            let (_, of_function) = f
            let (_, of_argument) = a
            let df <- of_function(g)
            let da <- of_argument(g)
            case (df, da)
                (D.Ok(h), D.Ok(x)) =>
                    apply(m, h, x)
                (D.Err(e), _) =>
                    return D.Err(e)
                (_, D.Err(e)) =>
                    return D.Err(e)
    define pair(a : Evaluation, b : Evaluation) : Evaluation !{} =
        let (left, _) = a
        let (right, _) = b
        return (C.Pair(left, right), at)
    where
        define at(g : D.List[Denotation]) : D.Result[Problem, Denotation] !{} =
            let (_, of_left) = a
            let (_, of_right) = b
            let x <- of_left(g)
            let y <- of_right(g)
            case (x, y)
                (D.Ok(p), D.Ok(q)) =>
                    return D.Ok(Couple(p, q))
                (D.Err(e), _) =>
                    return D.Err(e)
                (_, D.Err(e)) =>
                    return D.Err(e)
    define first(p : Evaluation) : Evaluation !{} =
        let (inner, _) = p
        return (C.Fst(inner), at)
    where
        define at(g : D.List[Denotation]) : D.Result[Problem, Denotation] !{} =
            let (_, of_pair) = p
            let x <- of_pair(g)
            case x
                D.Ok(Couple(a, _)) =>
                    return D.Ok(a)
                D.Ok(_) =>
                    return D.Err(NotAPair)
                D.Err(e) =>
                    return D.Err(e)
    define second(p : Evaluation) : Evaluation !{} =
        let (inner, _) = p
        return (C.Snd(inner), at)
    where
        define at(g : D.List[Denotation]) : D.Result[Problem, Denotation] !{} =
            let (_, of_pair) = p
            let x <- of_pair(g)
            case x
                D.Ok(Couple(_, b)) =>
                    return D.Ok(b)
                D.Ok(_) =>
                    return D.Err(NotAPair)
                D.Err(e) =>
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
                    case zs
                        D.Ok(combined) =>
                            return D.Ok(Proposition(combined))
                        D.Err(e) =>
                            return D.Err(e)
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
# keeping the first problem it meets.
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
                                pointwise(op, acc, mask)
                            D.Err(problem) =>
                                return D.Err(problem)
                    D.Err(problem) =>
                        return D.Err(problem)
```

## Whether a denotation fits a type

`fits(m, ent, prop, d, ty)` returns true when the denotation `d` may be assigned to a constant of type `ty` in the model `m`, where `ent` and `prop` are the types of entities and propositions. It is computed by the derived fold of the denotation. The following table gives the condition for each form of denotation in a model with $n$ worlds and $k$ entities.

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

By the table, a function type whose argument is not $e$ admits only the logical operations at their own types, since the domain of a graph is the set of entities and a closure fits no type. The domain and the rows of a graph are checked with `all` from the standard library.

`ill_fitting` in the root module finds the first constant of a term whose denotation does not fit its declared type. Thus a model that gives a quantifier to a constant of type $(t \to t) \to t$, or a closure to any constant, gives no value to a formula that uses that constant.

The block below defines `fits` and the private checks on the domain and the rows of a graph that it uses.

```qvr
define has_type(a : C.Lambda.Type, b : C.Lambda.Type) : Bool !{} =
    C.Lambda.Type.eq(a, b)

define in_range(e : Int, k : Int) : Bool !{} =
    return e >= 0 && e < k

family Fits : Type = C.Lambda.Type -> Bool !{}

# Every entity has a row, and the number of rows is exactly k.
define exact_domain(rows : D.List[Int * Fits], k : Int) : Bool !{} =
    let n <- D.length[Int * Fits](rows)
    let entities <- D.range(0, k)
    let covered <- D.all[Int](has_row, entities)
    return n == k && covered
where
    define has_row(e : Int) : Bool !{} =
        let found <- D.lookup[Int, Fits](D.eq_int, e, rows)
        case found
            D.Some(_) =>
                return true
            D.None =>
                return false

define rows_fit(rows : D.List[Int * Fits], b : C.Lambda.Type) : Bool !{} =
    D.all[Int * Fits](row_fits, rows)
where
    define row_fits(entry : Int * Fits) : Bool !{} =
        let (_, accepts) = entry
        accepts(b)

#! Whether a denotation has a type, in a model, given the types of entities
#! and propositions.
export define fits(m : Frame, ent : C.Lambda.Type, prop : C.Lambda.Type, d : Denotation, ty : C.Lambda.Type) : Bool !{} =
    let Finite(n, k, _) = m
    check_in(n, k, ent, prop, C.Arrow(prop, prop), d, ty)

define check_in(n : Int, k : Int, ent : C.Lambda.Type, prop : C.Lambda.Type, pp : C.Lambda.Type, d : Denotation, ty : C.Lambda.Type) : Bool !{} =
    let check <- Denotation.fold[Fits](entity, proposition, graph, negate, connect, connected, quantify, couple, point, closure, d)
    check(ty)
where
    define exactly(expected : C.Lambda.Type) : Fits !{} =
        return at
    where
        define at(t : C.Lambda.Type) : Bool !{} =
            has_type(t, expected)
    define reject(t : C.Lambda.Type) : Bool !{} =
        return false
    define entity(e : Int) : Fits !{} =
        let inside <- in_range(e, k)
        if inside then
            exactly(ent)
        else
            return reject
    define mask_at(mask : D.List[Bool], t : C.Lambda.Type) : Fits !{} =
        let length <- D.length[Bool](mask)
        if length == n then
            exactly(t)
        else
            return reject
    define proposition(mask : D.List[Bool]) : Fits !{} =
        mask_at(mask, prop)
    define graph(rows : D.List[Int * Fits]) : Fits !{} =
        return at
    where
        define at(t : C.Lambda.Type) : Bool !{} =
            case t
                C.Arrow(a, b) =>
                    let ok <- has_type(a, ent)
                    let domain <- exact_domain(rows, k)
                    let values <- rows_fit(rows, b)
                    return ok && domain && values
                C.Base(_) =>
                    return false
                C.Var(_) =>
                    return false
                C.Product(_, _) =>
                    return false
                C.Unit =>
                    return false
    define negate() : Fits !{} =
        exactly(pp)
    define connect(c : Connective) : Fits !{} =
        exactly(C.Arrow(prop, pp))
    define connected(c : Connective, mask : D.List[Bool]) : Fits !{} =
        mask_at(mask, pp)
    define quantify(q : Quantifier) : Fits !{} =
        exactly(C.Arrow(C.Arrow(ent, prop), prop))
    define couple(x : Fits, y : Fits) : Fits !{} =
        return at
    where
        define at(t : C.Lambda.Type) : Bool !{} =
            case t
                C.Product(a, b) =>
                    let left <- x(a)
                    let right <- y(b)
                    return left && right
                C.Base(_) =>
                    return false
                C.Var(_) =>
                    return false
                C.Arrow(_, _) =>
                    return false
                C.Unit =>
                    return false
    define point() : Fits !{} =
        exactly(C.Unit)
    define closure(env : D.List[Fits], body : C.Lambda.Term) : Fits !{} =
        return reject
```

## Tests

The tests use a model with two worlds, two entities, and no constants. The first test checks `pointwise` for each of the three connectives on one pair of propositions, with the implication taken in the direction that distinguishes it from its converse. The second test checks that the conjunction of a proposition with one value and a proposition with two is refused with `WrongLength(2)`.

The third test applies both quantifiers to a graph with a row for each entity and checks the two resulting propositions. It also checks that the universal quantifier applied to a graph without a row for the second entity returns `OutsideDomain(1)`. The fourth test gives both quantifiers a graph whose value is false at every entity in the second world, and it checks that the existential is false at that world and that the universal is false at both.

The last two tests concern `fits`. The fifth checks that the complete graph fits $e \to t$ and that the incomplete one does not. The sixth checks that a graph does not fit a product type, that a graph with a row of the wrong length does not fit $e \to t$, and that a pair of entities fits $e \times e$ and does not fit $e \to e$.

The tests support these claims for the propositions, graphs, and pairs written in the block below. No test checks the laws of a Boolean algebra for the world-by-world operations, and none applies a quantifier in a model without entities.

```qvr
define tiny() : Frame !{} =
    return Finite(2, 2, D.Nil)

define world_by_world() : Bool !{} =
    let a = D.Cons(true, D.Cons(false, D.Nil))
    let b = D.Cons(true, D.Cons(true, D.Nil))
    let both <- pointwise(Conjunction, a, b)
    let either <- pointwise(Disjunction, a, b)
    let implied <- pointwise(Implication, b, a)
    case (both, either, implied)
        (D.Ok(xs), D.Ok(ys), D.Ok(zs)) =>
            let both_match <- D.List.eq[Bool](D.eq_bool, xs, a)
            let either_matches <- D.List.eq[Bool](D.eq_bool, ys, b)
            let implication_matches <- D.List.eq[Bool](D.eq_bool, zs, a)
            return both_match && either_matches && implication_matches
        _ =>
            return false

# Propositions of one and two worlds have no pointwise combination.
define unequal_lengths() : Bool !{} =
    let short = D.Cons(true, D.Nil)
    let long = D.Cons(true, D.Cons(false, D.Nil))
    let r <- pointwise(Conjunction, short, long)
    case r
        D.Err(WrongLength(2)) =>
            return true
        _ =>
            return false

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

# A body false at every entity in the second world: the existential is false there,
# and the universal is false in both worlds.
define quantified_nowhere() : Bool !{} =
    let m <- tiny()
    let f = Graph(D.Cons((0, Proposition(D.Cons(true, D.Cons(false, D.Nil)))), D.Cons((1, Proposition(D.Cons(false, D.Cons(false, D.Nil)))), D.Nil)))
    let every <- apply(m, Quantify(Universal), f)
    let some <- apply(m, Quantify(Existential), f)
    case (every, some)
        (D.Ok(Proposition(xs)), D.Ok(Proposition(ys))) =>
            let universal_matches <- D.List.eq[Bool](D.eq_bool, xs, D.Cons(false, D.Cons(false, D.Nil)))
            let existential_matches <- D.List.eq[Bool](D.eq_bool, ys, D.Cons(true, D.Cons(false, D.Nil)))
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

test "propositions of different lengths are not combined" =
    expect unequal_lengths()

test "a quantifier combines the values at every entity" =
    expect quantified()

test "an existential is false where its body is false at every entity" =
    expect quantified_nowhere()

test "a graph fits a function type only with a row for each entity" =
    expect graphs_fit()

# A graph at a product type, a graph with a row of the wrong length, and a pair at a function type
# do not fit; the pair fits its product type.
define shapes_fit() : Bool * Bool * Bool * Bool !{} =
    let m <- tiny()
    let e = C.Base("e")
    let t = C.Base("t")
    let full = Graph(D.Cons((0, Proposition(D.Cons(true, D.Cons(false, D.Nil)))), D.Cons((1, Proposition(D.Cons(true, D.Cons(true, D.Nil)))), D.Nil)))
    let short_row = Graph(D.Cons((0, Proposition(D.Cons(true, D.Cons(false, D.Nil)))), D.Cons((1, Proposition(D.Cons(true, D.Nil))), D.Nil)))
    let pair = Couple(Entity(0), Entity(1))
    let graph_as_pair <- fits(m, e, t, full, C.Product(e, t))
    let wrong_row <- fits(m, e, t, short_row, C.Arrow(e, t))
    let pair_as_function <- fits(m, e, t, pair, C.Arrow(e, e))
    let pair_as_pair <- fits(m, e, t, pair, C.Product(e, e))
    return (graph_as_pair, wrong_row, pair_as_function, pair_as_pair)

test "a value fits only a type of its own form" =
    expect shapes_fit() == (false, false, false, true)
```

## References

- Girard, J.-Y., Lafont, Y., & Taylor, P. (1989). *Proofs and Types*. Cambridge University Press. [paultaylor.eu/stable/prot.pdf](https://www.paultaylor.eu/stable/prot.pdf)
- Tait, W. W. (1967). Intensional interpretations of functionals of finite type I. *Journal of Symbolic Logic*, 32(2), 198–212. [doi:10.2307/2271658](https://doi.org/10.2307/2271658)
