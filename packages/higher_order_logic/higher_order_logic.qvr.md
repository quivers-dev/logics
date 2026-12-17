---
title: "Higher-order logic in finite models"
description: "Evaluates simply typed lambda terms in finite intensional models, with propositions as sets of worlds and entailment over classes of models."
---

In higher-order logic in the style of [Church (1940)](https://doi.org/10.2307/2266170), a formula is a simply typed
lambda term of the type of propositions, and its connectives and quantifiers are constants of suitable types. A
semantic theory that computes meanings as lambda terms ends by evaluating them in a model. This module gives that
evaluation in finite intensional models: a model has finitely many worlds and entities, a proposition is the set of
worlds where it is true, and a judgment $\Gamma \vdash A$ is satisfied in a model when $A$ is true at every world where
all of $\Gamma$ is. Entailment over a class of models is `logic.Consequence`.

The vocabulary fixes the constants and their types, and a model fixes their denotations. Nothing here depends on the
name of a constant: a model says which constant denotes negation, or the universal quantifier, by giving it that
denotation.

## Vocabularies and models

A `Vocabulary` gives the type of each constant, as a signature of `lambda_calculus`, the type of entities and the type
of propositions.

A model has $n$ worlds, numbered $0, \dots, n - 1$, a domain of entities $\{0, \dots, k - 1\}$, and a denotation for
each constant it interprets. A denotation is

- an entity $e < k$;
- a proposition, the list of its truth values at the $n$ worlds;
- a function on entities, by its graph, which lists its value at each entity in its domain;
- negation, a binary connective (conjunction, disjunction or implication), with its first argument once it has
  one, or a quantifier (universal or existential) over the entities;
- a pair, the unit, or the closure of a lambda term over the denotations of its free variables. Closures arise only
  in evaluation; a model does not give one to a constant.

The operations act world by world:

$$
[\![\neg p]\!]_w = 1 - [\![p]\!]_w, \qquad [\![p \wedge q]\!]_w = \min([\![p]\!]_w, [\![q]\!]_w), \qquad
[\![\forall f]\!]_w = \min_{e < k} [\![f(e)]\!]_w,
$$

and likewise for disjunction, implication and the existential quantifier. The quantifiers range over entities only: a model
cannot give a constant the meaning of quantification over propositions or functions.

```qvr
import std.data as D
import logic as L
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

`denote` computes the denotation of a term, given the denotations of its free variables, and `apply` applies a
function denotation to an argument. A model need not give every constant a denotation of its type, so each step checks
the shape of what it receives and returns a `Problem` when the shape is wrong.

Neither recursion is structural: applying a closure evaluates the closure's body. `value` evaluates a term only under
two conditions: the term has the type of propositions under the vocabulary, and every constant it uses has a denotation
of its declared type that contains no closure (see `fits` below). Under these conditions evaluation ends. Every closure
met is then the closure of a subterm of the typed term over denotations of the right types, so evaluation by closures
follows a reduction sequence of a typed term, and every typed term is strongly normalizing
([Tait, 1967](https://doi.org/10.2307/2271658)). The operations of the model evaluate no terms of their own; a
quantifier applies its argument to each of the $k$ entities.

```qvr
define lookup(entries : D.List[String * Denotation], name : String) : D.Option[Denotation] !{} =
    case entries
        D.Nil =>
            return D.None
        D.Cons((n, d), rest) =>
            if n == name then
                return D.Some(d)
            else
                lookup(rest, name)

define row(graph : D.List[Int * Denotation], e : Int) : D.Result[Problem, Denotation] !{} =
    case graph
        D.Nil =>
            return D.Err(OutsideDomain(e))
        D.Cons((x, d), rest) =>
            if x == e then
                return D.Ok(d)
            else
                row(rest, e)

define pointwise(c : Connective, xs : D.List[Bool], ys : D.List[Bool]) : D.List[Bool] !{} =
    case (xs, ys)
        (D.Cons(x, r), D.Cons(y, t)) =>
            let rest <- pointwise(c, r, t)
            case c
                Conjunction =>
                    return D.Cons(x && y, rest)
                Disjunction =>
                    return D.Cons(x || y, rest)
                Implication =>
                    return D.Cons((not x) || y, rest)
        _ =>
            return D.Nil

define complement(xs : D.List[Bool]) : D.List[Bool] !{} =
    case xs
        D.Nil =>
            return D.Nil
        D.Cons(x, rest) =>
            let more <- complement(rest)
            return D.Cons(not x, more)

define worlds_of(m : Frame) : Int !{} =
    let Finite(n, _, _) = m
    return n

define proposition_of(m : Frame, d : Denotation) : D.Result[Problem, D.List[Bool]] !{} =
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
                    quantify(m, Conjunction, x, 0, k, start)
                Existential =>
                    let start <- D.replicate[Bool](n, false)
                    quantify(m, Disjunction, x, 0, k, start)
        _ =>
            return D.Err(NotAFunction)

# Combine the values of `f` at the entities e, ..., k - 1 into `acc`.
define quantify(m : Frame, op : Connective, f : Denotation, e : Int, k : Int, acc : D.List[Bool]) : D.Result[Problem, Denotation] !{} =
    if e >= k then
        return D.Ok(Proposition(acc))
    else
        let r <- apply(m, f, Entity(e))
        case r
            D.Ok(d) =>
                let p <- proposition_of(m, d)
                case p
                    D.Ok(mask) =>
                        let next <- pointwise(op, acc, mask)
                        quantify(m, op, f, e + 1, k, next)
                    D.Err(problem) =>
                        return D.Err(problem)
            D.Err(problem) =>
                return D.Err(problem)
```

## Denotations of their types

`fits` checks a denotation against a type, by recursion on the denotation: an entity in the domain at the type of
entities; a proposition of length $n$ at the type of propositions; a graph at $e \to B$ whose domain is exactly the
$k$ entities and whose every row has type $B$; negation at $t \to t$, a connective at $t \to t \to t$, a connective
with its first argument (a proposition of length $n$) at $t \to t$, and a quantifier at $(e \to t) \to t$; a pair at
a product of the types of its parts and the unit at the unit type. A closure fits no type. `ill_fitting` finds the
first constant of a term whose denotation does not fit its declared type, and so a model that gives a quantifier to a
constant of type $(t \to t) \to t$, or a closure to any constant, gives no value to a formula that uses it.

```qvr
define has_type(a : C.Lambda.Type, b : C.Lambda.Type) : Bool !{} =
    C.Lambda.Type.eq(a, b)

define in_range(e : Int, k : Int) : Bool !{} =
    return e >= 0 && e < k

# Every entity 0, ..., k - 1 has a row, and every row is an entity: with as
# many rows as entities, the domain is exactly the entities.
define exact_domain(rows : D.List[Int * Denotation], k : Int) : Bool !{} =
    let n <- D.length[Int * Denotation](rows)
    let keys <- each_key(rows, k)
    let covered <- covers(rows, 0, k)
    return n == k && keys && covered
where
    define each_key(rest : D.List[Int * Denotation], size : Int) : Bool !{} =
        case rest
            D.Nil =>
                return true
            D.Cons((e, _), more) =>
                let ok <- in_range(e, size)
                if ok then
                    each_key(more, size)
                else
                    return false
    define covers(table : D.List[Int * Denotation], e : Int, size : Int) : Bool !{} =
        if e >= size then
            return true
        else
            let found <- row(table, e)
            case found
                D.Ok(_) =>
                    covers(table, e + 1, size)
                D.Err(_) =>
                    return false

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
                    let values <- rows_fit(rows, b)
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
    define rows_fit(rest : D.List[Int * Denotation], b : C.Lambda.Type) : Bool !{} =
        case rest
            D.Nil =>
                return true
            D.Cons((_, x), more) =>
                let ok <- fits(m, ent, prop, x, b)
                if ok then
                    rows_fit(more, b)
                else
                    return false
```

## Formulas, contexts and models

`Logic(V)` is higher-order logic over the vocabulary `V`, with formulas, list contexts and finite models. The value of
a formula is its proposition, or the reason it has none: it does not have the type of propositions under `V`, or the
model does not interpret a constant it uses, or gives one a denotation that does not fit its declared type. A judgment with a formula that has no
value has no satisfaction status either:

$$
M \vDash \Gamma \vdash A \iff \bigcap_{B \in \Gamma} [\![B]\!]_M \subseteq [\![A]\!]_M,
$$

when every formula has a value in $M$, with the empty intersection the set of all worlds. Two formulas are equal when they
differ at most in the names of bound variables, so a term with an annotated binder is distinct from the same term without
the annotation, and equality does not reduce either side.

```qvr
family HigherFormula : Type = C.Lambda.Term

#! Equality of formulas, up to the names of bound variables.
export module TermEquality : L.Equality
    export family Formula : Type = HigherFormula
    export define same_formula(a : C.Lambda.Term, b : C.Lambda.Term) : Bool !{} =
        C.Lambda.Term.eq(a, b)

define meet(xs : D.List[Bool], ys : D.List[Bool]) : D.List[Bool] !{} =
    pointwise(Conjunction, xs, ys)

define within(xs : D.List[Bool], ys : D.List[Bool]) : Bool !{} =
    case (xs, ys)
        (D.Cons(x, r), D.Cons(y, s)) =>
            if x && (not y) then
                return false
            else
                within(r, s)
        _ =>
            return true

#! Higher-order logic over a vocabulary, in finite models.
export module Logic(V : Vocabulary)
    module Typing = C.Typing(V)
    module Lists = L.ListContexts(TermEquality)
    export family Formula : Type = HigherFormula
    export family Context : Type = D.List[C.Lambda.Term]
    export family Model : Type = Frame
    export family Value : Type = D.Result[Problem, D.List[Bool]]

    export define same_formula(a : C.Lambda.Term, b : C.Lambda.Term) : Bool !{} =
        C.Lambda.Term.eq(a, b)

    # The first constant of `t` that the model does not interpret, or whose
    # denotation does not fit its declared type.
    define ill_fitting(m : Frame, t : C.Lambda.Term) : D.Option[Problem] !{} =
        case t
            C.Const(name) =>
                let Finite(_, _, entries) = m
                let found <- lookup(entries, name)
                let declared <- V.constant_type(name)
                case (found, declared)
                    (D.Some(d), D.Some(ty)) =>
                        let ent <- V.entity()
                        let prop <- V.proposition()
                        let ok <- fits(m, ent, prop, d, ty)
                        if ok then
                            return D.None
                        else
                            return D.Some(Mistyped(name))
                    (D.None, _) =>
                        return D.Some(Uninterpreted(name))
                    (_, D.None) =>
                        return D.Some(IllTyped(C.UnknownConstant(name)))
            C.Lam(_, body) =>
                ill_fitting(m, body)
            C.App(f, x) =>
                either(m, f, x)
            C.Pair(x, y) =>
                either(m, x, y)
            C.Fst(p) =>
                ill_fitting(m, p)
            C.Snd(p) =>
                ill_fitting(m, p)
            _ =>
                return D.None

    define either(m : Frame, x : C.Lambda.Term, y : C.Lambda.Term) : D.Option[Problem] !{} =
        let left <- ill_fitting(m, x)
        case left
            D.Some(_) =>
                return left
            D.None =>
                ill_fitting(m, y)

    #! The worlds where a formula is true, or why it has no value. The formula
    #! must have the type of propositions, and every constant it uses must
    #! have a denotation of its declared type, before it is evaluated.
    export define value(m : Frame, a : C.Lambda.Term) : D.Result[Problem, D.List[Bool]] !{} =
        let goal <- V.proposition()
        let typed <- Typing.elaborate(D.Nil, a, goal)
        case typed
            D.Err(p) =>
                return D.Err(IllTyped(p))
            D.Ok(_) =>
                let wrong <- ill_fitting(m, a)
                case wrong
                    D.Some(p) =>
                        return D.Err(p)
                    D.None =>
                        let d <- denote(m, D.Nil, a)
                        case d
                            D.Ok(x) =>
                                proposition_of(m, x)
                            D.Err(e) =>
                                return D.Err(e)

    export define satisfies(m : Frame, premises : D.List[C.Lambda.Term], conclusion : C.Lambda.Term) : L.Status !{} =
        let n <- worlds_of(m)
        let start <- D.replicate[Bool](n, true)
        let both <- premise_mask(m, premises, start)
        let c <- value(m, conclusion)
        case (both, c)
            (D.Ok(p), D.Ok(q)) =>
                let ok <- within(p, q)
                if ok then
                    return L.Satisfied
                else
                    return L.Unsatisfied
            _ =>
                return L.NoValue

    define premise_mask(m : Frame, premises : D.List[C.Lambda.Term], acc : D.List[Bool]) : D.Result[Problem, D.List[Bool]] !{} =
        case premises
            D.Nil =>
                return D.Ok(acc)
            D.Cons(a, rest) =>
                let v <- value(m, a)
                case v
                    D.Ok(mask) =>
                        let next <- meet(acc, mask)
                        premise_mask(m, rest, next)
                    D.Err(e) =>
                        return D.Err(e)

    export define single(a : C.Lambda.Term) : D.List[C.Lambda.Term] !{} =
        Lists.single(a)

    export define weakenings(g : D.List[C.Lambda.Term], a : C.Lambda.Term) : D.List[D.List[C.Lambda.Term]] !{} =
        Lists.weakenings(g, a)

    export define cuts(outer : D.List[C.Lambda.Term], a : C.Lambda.Term, inner : D.List[C.Lambda.Term]) : D.List[D.List[C.Lambda.Term]] !{} =
        Lists.cuts(outer, a, inner)
```

## A model of three worlds

The vocabulary has entities `ada`, `bo` and `cy` of type $e$, the predicate `sleep` of type $e \to t$, `not` of type
$t \to t$, `and` of type $t \to t \to t$ and `every` of type $(e \to t) \to t$. The model has three worlds and two
entities. Ada sleeps in the first and third worlds and Bo in the second, so `sleep ada` has the value
$[1, 0, 1]$. The model does not interpret `cy`. Typing refuses `sleep sleep` and the self-application
$(\lambda x.\, x\, x)\, (\lambda x.\, x\, x)$, which has no normal form, before evaluation begins.

```qvr
module Words : Vocabulary
    export define constant_type(name : String) : D.Option[C.Lambda.Type] !{} =
        let e = C.Base("e")
        let t = C.Base("t")
        if name == "ada" || name == "bo" || name == "cy" then
            return D.Some(e)
        else
            if name == "sleep" then
                return D.Some(C.Arrow(e, t))
            else
                if name == "not" then
                    return D.Some(C.Arrow(t, t))
                else
                    if name == "and" then
                        return D.Some(C.Arrow(t, C.Arrow(t, t)))
                    else
                        if name == "every" then
                            return D.Some(C.Arrow(C.Arrow(e, t), t))
                        else
                            if name == "rain" then
                                return D.Some(t)
                            else
                                if name == "vacuous" then
                                    return D.Some(C.Arrow(C.Arrow(t, t), t))
                                else
                                    return D.None
    export define entity() : C.Lambda.Type !{} =
        return C.Base("e")
    export define proposition() : C.Lambda.Type !{} =
        return C.Base("t")

module HOL = Logic(Words)

define mask(a : Bool, b : Bool, c : Bool) : D.List[Bool] !{} =
    return D.Cons(a, D.Cons(b, D.Cons(c, D.Nil)))

#! Three worlds; Ada sleeps in the first and third, Bo in the second.
define model() : Frame !{} =
    let ada <- mask(true, false, true)
    let bo <- mask(false, true, false)
    let sleep = Graph(D.Cons((0, Proposition(ada)), D.Cons((1, Proposition(bo)), D.Nil)))
    let entries = D.Cons(("ada", Entity(0)), D.Cons(("bo", Entity(1)), D.Cons(("sleep", sleep), D.Cons(("not", Negate), D.Cons(("and", Connect(Conjunction)), D.Cons(("every", Quantify(Universal)), D.Nil))))))
    return Finite(3, 2, entries)

#! The same model, with a proposition of the wrong length for Bo.
define malformed() : Frame !{} =
    let ada <- mask(true, false, true)
    let sleep = Graph(D.Cons((0, Proposition(ada)), D.Cons((1, Proposition(D.Cons(true, D.Nil))), D.Nil)))
    return Finite(3, 2, D.Cons(("ada", Entity(0)), D.Cons(("bo", Entity(1)), D.Cons(("sleep", sleep), D.Nil))))

define sleeps(name : String) : C.Lambda.Term !{} =
    return C.App(C.Const("sleep"), C.Const(name))

define same_mask(xs : D.List[Bool], ys : D.List[Bool]) : Bool !{} =
    case (xs, ys)
        (D.Nil, D.Nil) =>
            return true
        (D.Cons(x, r), D.Cons(y, t)) =>
            if x == y then
                same_mask(r, t)
            else
                return false
        _ =>
            return false

define value_is(a : C.Lambda.Term, expected : D.List[Bool]) : Bool !{} =
    let m <- model()
    let v <- HOL.value(m, a)
    case v
        D.Ok(xs) =>
            same_mask(xs, expected)
        D.Err(_) =>
            return false

define fixture() : Bool !{} =
    let a <- sleeps("ada")
    let expected <- mask(true, false, true)
    value_is(a, expected)

# (λx. sleep x) ada has the value of sleep ada.
define beta_respected() : Bool !{} =
    let redex = C.App(C.Lam(C.Omitted, C.App(C.Const("sleep"), C.Lambda.Term.var(0))), C.Const("ada"))
    let expected <- mask(true, false, true)
    value_is(redex, expected)

define connectives() : Bool !{} =
    let a <- sleeps("ada")
    let b <- sleeps("bo")
    let negated = C.App(C.Const("not"), a)
    let both = C.App(C.App(C.Const("and"), a), b)
    let everyone = C.App(C.Const("every"), C.Const("sleep"))
    let someone_awake = C.App(C.Const("not"), C.App(C.Const("every"), C.Lam(C.Omitted, C.App(C.Const("sleep"), C.Lambda.Term.var(0)))))
    let first <- mask(false, true, false)
    let nowhere <- mask(false, false, false)
    let everywhere <- mask(true, true, true)
    let x <- value_is(negated, first)
    let y <- value_is(both, nowhere)
    let z <- value_is(everyone, nowhere)
    let w <- value_is(someone_awake, everywhere)
    return x && y && z && w

define refusals() : Bool !{} =
    let m <- model()
    let bad <- malformed()
    let cy <- sleeps("cy")
    let dee <- sleeps("dee")
    let self = C.Lam(C.Omitted, C.App(C.Lambda.Term.var(0), C.Lambda.Term.var(0)))
    let omega = C.App(self, self)
    let uninterpreted <- HOL.value(m, cy)
    let unknown <- HOL.value(m, dee)
    let clash <- HOL.value(m, C.App(C.Const("sleep"), C.Const("sleep")))
    let looping <- HOL.value(m, omega)
    let short <- HOL.value(bad, C.App(C.Const("sleep"), C.Const("bo")))
    let length <- proposition_of(m, Proposition(D.Cons(true, D.Nil)))
    case (uninterpreted, unknown, clash, looping, short, length)
        (D.Err(Uninterpreted("cy")), D.Err(IllTyped(C.UnknownConstant("dee"))), D.Err(IllTyped(C.Clash(_, _))), D.Err(IllTyped(C.Cyclic(_, _))), D.Err(Mistyped("sleep")), D.Err(WrongLength(1))) =>
            return true
        _ =>
            return false

# The model, with one constant's denotation replaced.
define with_entry(name : String, d : Denotation) : Frame !{} =
    let base <- model()
    let Finite(n, k, entries) = base
    return Finite(n, k, D.Cons((name, d), entries))

define rain() : Denotation !{} =
    let xs <- mask(true, true, false)
    return Proposition(xs)

define mistyped(name : String, d : Denotation, a : C.Lambda.Term) : Bool !{} =
    let r <- rain()
    let base <- with_entry("rain", r)
    let Finite(n, k, entries) = base
    let m = Finite(n, k, D.Cons((name, d), entries))
    let v <- HOL.value(m, a)
    case v
        D.Err(Mistyped(found)) =>
            return found == name
        _ =>
            return false

# Each kind of denotation at a type it does not have. The last two are an
# untyped closure that would loop, and a quantifier given to a constant of
# type (t → t) → t, which would give a value to the vacuous abstraction
# λx. rain.
define each_refusal() : Bool * Bool * Bool * Bool * Bool * Bool * Bool * Bool * Bool !{} =
    let ada <- sleeps("ada")
    let rain_term = C.Const("rain")
    let ada_mask <- mask(true, false, true)
    let half = Graph(D.Cons((0, Proposition(ada_mask)), D.Nil))
    let wrong_row = Graph(D.Cons((0, Proposition(ada_mask)), D.Cons((1, Entity(0)), D.Nil)))
    let self = C.Lam(C.Omitted, C.App(C.Lambda.Term.var(0), C.Lambda.Term.var(0)))
    let omega = C.App(self, self)
    let not_rain = C.App(C.Const("not"), rain_term)
    let vacuous = C.App(C.Const("vacuous"), C.Lam(C.Omitted, rain_term))
    let one <- mistyped("ada", Entity(5), ada)
    let two <- mistyped("rain", Proposition(D.Cons(true, D.Nil)), rain_term)
    let three <- mistyped("sleep", half, ada)
    let four <- mistyped("sleep", wrong_row, ada)
    let five <- mistyped("not", Connect(Conjunction), not_rain)
    let six <- mistyped("not", Connected(Conjunction, D.Cons(true, D.Nil)), not_rain)
    let seven <- mistyped("sleep", Closure(D.Nil, rain_term), ada)
    let eight <- mistyped("sleep", Closure(D.Nil, omega), ada)
    let nine <- mistyped("vacuous", Quantify(Universal), vacuous)
    return (one, two, three, four, five, six, seven, eight, nine)

# A satisfaction judgment with a mistyped constant has no value.
define mistyped_no_value() : Bool !{} =
    let m <- with_entry("ada", Entity(5))
    let a <- sleeps("ada")
    let status <- HOL.satisfies(m, D.Cons(a, D.Nil), a)
    return status == L.NoValue

module Class : L.ModelClass
    export family Model : Type = Frame
    export define members() : D.List[Frame] !{} =
        let m <- model()
        return D.Cons(m, D.Nil)

module InModel = L.Consequence(HOL, Class)
module InModelLaws = L.Laws(InModel, HOL)
module InModelVerdicts = L.VerdictLaws(InModel)

define consequence_in_model() : Bool * Bool * Bool !{} =
    let a <- sleeps("ada")
    let b <- sleeps("bo")
    let both = C.App(C.App(C.Const("and"), a), b)
    let yes <- InModel.entails(D.Cons(a, D.Nil), a)
    let no <- InModel.entails(D.Cons(a, D.Nil), b)
    let elim <- InModel.entails(D.Cons(both, D.Nil), b)
    let x <- InModel.holds(yes)
    let y <- InModel.refuted(no)
    let z <- InModel.holds(elim)
    return (x, y, z)

# sleep cy ⊢ sleep cy is neither holding nor refuted: cy has no denotation.
define no_value_is_undecided() : Bool !{} =
    let a <- sleeps("ada")
    let cy <- sleeps("cy")
    let v <- InModel.entails(D.Cons(cy, D.Nil), cy)
    let yes <- InModel.holds(v)
    let no <- InModel.refuted(v)
    let found <- InModelLaws.reflexivity(D.Cons(a, D.Cons(cy, D.Nil)))
    let exclusive <- InModelVerdicts.exclusive(D.Cons(v, D.Nil))
    let ok <- L.clean[L.Survey[Frame]](exclusive)
    case found
        L.Undecided(t) =>
            let same <- C.Lambda.Term.eq(t, cy)
            return same && (not yes) && (not no) && ok
        _ =>
            return false

test "sleep ada denotes the worlds where Ada sleeps" =
    expect fixture()

test "values respect beta" =
    expect beta_respected()

test "the model gives the connectives and the quantifier their denotations" =
    expect connectives()

test "a formula without a value says why" =
    expect refusals()

test "a constant whose denotation does not fit its type gives no value" =
    expect each_refusal() == (true, true, true, true, true, true, true, true, true)
    expect mistyped_no_value()

test "consequence in the model" =
    expect consequence_in_model() == (true, true, true)

test "a judgment without a value is undecided, not refuted" =
    expect no_value_is_undecided()
```
