---
title: "Higher-order logic in finite models"
description: "Evaluates simply typed lambda terms in finite intensional models, with propositions as sets of worlds and entailment over classes of models."
---

A semantic theory that computes the meaning of a sentence as a lambda term needs a model in which to evaluate the term before it can say where the sentence is true or what it entails. In higher-order logic in the style of [Church (1940)](https://doi.org/10.2307/2266170), a formula is a simply typed lambda term of the type of propositions, and its connectives and quantifiers are constants of suitable types. This package computes the worlds of a finite model at which such a formula is true and decides whether one formula follows from others in that model.

This module evaluates formulas in finite intensional models. A model has finitely many worlds and entities, a proposition is the set of worlds at which it is true, and a judgment $\Gamma \vdash A$ is satisfied in a model when $A$ is true at every world at which every member of $\Gamma$ is true. Entailment over a class of models is `logic.Consequence` applied to the logic defined here.

The module contains no proof system. It does not check or search for derivations, and a verdict concerns only the models that the caller lists.

The vocabulary fixes the constants and their types, and a model fixes their denotations. No definition here depends on the name of a constant, since a model determines which constant denotes negation, or the universal quantifier, by giving it that denotation.

The vocabularies and models are defined in [`higher_order_logic.models`](higher_order_logic/models.qvr.md) and the denotations in [`higher_order_logic.denotations`](higher_order_logic/denotations.qvr.md), which re-exports the former. The block below imports `higher_order_logic.denotations` and exports it again, so that all of these definitions are available under the name `higher_order_logic`.

```qvr
import std.data as D
import logic as L
import lambda_calculus as C
export import higher_order_logic.denotations as Denotations
open Denotations
```

## Formulas, contexts, and models

We write $[\![A]\!]_M$ for the set of worlds of a model $M$ at which a formula $A$ is true. The functor `Logic(V)` is higher-order logic over the vocabulary `V`: its formulas are terms of `lambda_calculus`, its contexts are lists of formulas, and its models are the finite models of `higher_order_logic.models`.

`Logic(V)` has the operations that the `Satisfaction` signature of the `logic` package requires, and all of them are pure. The declaration of `Logic` does not ascribe that signature. The type checker establishes the conformance for one vocabulary, at the point where the tests below pass `Logic(Words)` to `L.Consequence`.

`value(m, a)` returns the proposition that `a` denotes in `m`, as a list with one truth value for each world, or the reason that `a` has none. There are three reasons: (i) `a` does not have the type of propositions under `V`, which gives `IllTyped`; (ii) `m` does not interpret a constant of `a`, which gives `Uninterpreted`; and (iii) `m` gives a constant a denotation that does not fit its declared type, which gives `Mistyped`.

`value` checks the type first and then reports the first constant, in left-to-right order, that falls under (ii) or (iii). The private `ill_fitting` finds that constant as the derived fold of the term, which keeps the problem of the left part of an application or a pair when both parts have one. Evaluation begins only after these checks pass.

`satisfies(m, premises, conclusion)` implements the following condition, which applies when every formula of the judgment has a value in $M$ and in which the empty intersection is the set of all worlds.

$$
M \vDash \Gamma \vdash A \iff \bigcap_{B \in \Gamma} [\![B]\!]_M \subseteq [\![A]\!]_M.
$$

A judgment that contains a formula without a value has no satisfaction status, and `satisfies` returns `L.NoValue` for it. The intersection is computed by a fold over the premises that keeps the problem of the first premise without a value and evaluates no premise after it.

`satisfies` also returns `L.NoValue` when the intersection of the premises and the value of the conclusion differ in length. This case does not arise for propositions that `value` returns, since each of them has one truth value for each world of the model.

`same_formula`, which `TermEquality` also exports, is the syntactic equality of `lambda_calculus` terms. Two formulas are equal when they differ at most in the names of bound variables. A term with an annotated binder is thus distinct from the same term without the annotation, and equality does not reduce either side.

`single`, `weakenings`, and `cuts` are the list-context operations of `L.ListContexts`, which the law checkers of `logic` use. The block below defines `TermEquality`, two private operations on propositions, and the functor `Logic`.

```qvr
family HigherFormula : Type = C.Lambda.Term

#! Equality of formulas, up to the names of bound variables.
export module TermEquality : L.Equality
    export family Formula : Type = HigherFormula
    export define same_formula(a : C.Lambda.Term, b : C.Lambda.Term) : Bool !{} =
        C.Lambda.Term.eq(a, b)

define meet(xs : D.List[Bool], ys : D.List[Bool]) : D.Result[Problem, D.List[Bool]] !{} =
    pointwise(Conjunction, xs, ys)

define within(xs : D.List[Bool], ys : D.List[Bool]) : D.Result[Problem, Bool] !{} =
    let implied <- pointwise(Implication, xs, ys)
    case implied
        D.Ok(zs) =>
            let holds <- D.all[Bool](truth, zs)
            return D.Ok(holds)
        D.Err(e) =>
            return D.Err(e)
where
    define truth(x : Bool) : Bool !{} =
        return x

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
    # denotation does not fit its declared type: the derived fold of the term,
    # which takes the leftmost such constant.
    define ill_fitting(m : Frame, t : C.Lambda.Term) : D.Option[Problem] !{} =
        C.Lambda.Term.fold[D.Option[Problem]](constant, abstraction, either, either, same, same, nothing, variable, t)
    where
        define constant(name : String) : D.Option[Problem] !{} =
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
        define abstraction(a : C.Lambda.Annotation, body : D.Option[Problem]) : D.Option[Problem] !{} =
            return body
        define either(x : D.Option[Problem], y : D.Option[Problem]) : D.Option[Problem] !{} =
            case x
                D.Some(_) =>
                    return x
                D.None =>
                    return y
        define same(x : D.Option[Problem]) : D.Option[Problem] !{} =
            return x
        define nothing() : D.Option[Problem] !{} =
            return D.None
        define variable(i : Int) : D.Option[Problem] !{} =
            return D.None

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
        let both <- D.fold_left[C.Lambda.Term, D.Result[Problem, D.List[Bool]]](premise, D.Ok(start), premises)
        let c <- value(m, conclusion)
        case (both, c)
            (D.Ok(p), D.Ok(q)) =>
                let ok <- within(p, q)
                case ok
                    D.Ok(true) =>
                        return L.Satisfied
                    D.Ok(false) =>
                        return L.Unsatisfied
                    D.Err(_) =>
                        return L.NoValue
            _ =>
                return L.NoValue
    where
        define premise(done : D.Result[Problem, D.List[Bool]], a : C.Lambda.Term) : D.Result[Problem, D.List[Bool]] !{} =
            case done
                D.Err(_) =>
                    return done
                D.Ok(acc) =>
                    let v <- value(m, a)
                    case v
                        D.Ok(mask) =>
                            meet(acc, mask)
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

The tests use one vocabulary and one model. The vocabulary has the constants `ada`, `bo`, and `cy` of type $e$, the predicate `sleep` of type $e \to t$, `not` of type $t \to t$, `and` of type $t \to t \to t$, and `every` of type $(e \to t) \to t$. It also declares `rain` of type $t$ and `vacuous` of type $(t \to t) \to t$, which only the tests of ill-fitting denotations use.

The model has three worlds and two entities. Ada sleeps in the first and third worlds and Bo in the second, so `sleep ada` has the value $[1, 0, 1]$, and the model does not interpret `cy`.

The block below defines the vocabulary `Words`, the model and its variants, and nine tests. The tests check the following observations about this model, and they support no claim about other vocabularies or models.

1. The values of `sleep ada`, of the redex $(\lambda x.\, \mathit{sleep}\, x)\, \mathit{ada}$, and of four formulas built with `not`, `and`, and `every` are the lists computed by hand from the model. The redex test covers one instance of invariance under beta reduction.
2. Five formulas have no value, each for a different reason: (i) `sleep cy` uses a constant that the model does not interpret; (ii) `sleep dee` uses a constant that the vocabulary does not declare; (iii) typing refuses `sleep sleep` with a `Clash`; (iv) typing refuses the self-application $(\lambda x.\, x\, x)\, (\lambda x.\, x\, x)$ with `Cyclic`; and (v) `value` returns `Mistyped` for `sleep bo` in a variant of the model whose graph for `sleep` gives Bo a proposition with one truth value. The self-application has no normal form, and typing refuses it before evaluation begins. The same test checks that `proposition_of` refuses a proposition with one truth value in the model with `WrongLength(1)`.
3. Nine variants of the model give a constant a denotation that does not fit its declared type, and in each `value` returns `Mistyped` with the name of that constant for the formula that uses it. The variants include a closure whose evaluation would not terminate and a quantifier at the type $(t \to t) \to t$. The same test checks that `satisfies` returns `L.NoValue` for a judgment whose formulas use a mistyped constant.
4. Over the class that contains only this model, `sleep ada` entails itself and does not entail `sleep bo`, and each of three conjunctions entails one of its conjuncts.
5. The judgment from `sleep cy` to itself neither holds nor is refuted, and the reflexivity checker reports it as undecided.
6. The quantifier `every` has the values computed by hand from the model on three arguments: a closure given to it directly, the same closure reaching it through a beta redex, and a closure whose body contains a second quantifier. Typing refuses `every` applied to $\lambda x.\, x$, whose body is not a proposition, before evaluation begins.

The three conjunctions of the fourth observation differ in what they test. The third judgment of the first test of consequence, from the conjunction of `sleep ada` and `sleep bo` to `sleep bo`, holds in this model because the conjunction is true at no world, and so it does not test conjunction elimination.

A further test thus uses premises that are true at some world. The conjunction of `sleep ada` and `not (sleep bo)` is true at the first and third worlds, and it entails `sleep ada` and does not entail `sleep bo`. The conjunction of `not (every sleep)` and `sleep ada` is true exactly where Ada sleeps, since its first conjunct is true at every world, and it entails `sleep ada`.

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
    D.List.eq[Bool](D.eq_bool, xs, ys)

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

# and (sleep ada) (not (sleep bo)) is true at the first and third worlds,
# where sleep ada is true and sleep bo is false. The left conjunct follows,
# and sleep bo is refuted at the first world. not (every sleep) is true at
# every world, so its conjunction with sleep ada is true exactly where sleep
# ada is, and sleep ada follows from it.
define conjunction_elimination() : Bool * Bool * Bool !{} =
    let a <- sleeps("ada")
    let b <- sleeps("bo")
    let not_b = C.App(C.Const("not"), b)
    let premise = C.App(C.App(C.Const("and"), a), not_b)
    let someone_awake = C.App(C.Const("not"), C.App(C.Const("every"), C.Const("sleep")))
    let awake_and_a = C.App(C.App(C.Const("and"), someone_awake), a)
    let left <- InModel.entails(D.Cons(premise, D.Nil), a)
    let other <- InModel.entails(D.Cons(premise, D.Nil), b)
    let right <- InModel.entails(D.Cons(awake_and_a, D.Nil), a)
    let x <- InModel.holds(left)
    let y <- InModel.refuted(other)
    let z <- InModel.holds(right)
    return (x, y, z)

# sleep cy ⊢ sleep cy is neither holding nor refuted: cy has no denotation.
define no_value_is_undecided() : Bool !{} =
    let a <- sleeps("ada")
    let cy <- sleeps("cy")
    let v <- InModel.entails(D.Cons(cy, D.Nil), cy)
    let yes <- InModel.holds(v)
    let no <- InModel.refuted(v)
    let found <- InModelLaws.reflexivity(D.Cons(a, D.Cons(cy, D.Nil)))
    case found
        L.Undecided(t) =>
            let same <- C.Lambda.Term.eq(t, cy)
            return same && (not yes) && (not no)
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

# The quantifier is the one constant that applies a closure: it evaluates its argument at each of
# the finitely many entities. A closure reaching it through a beta redex, a quantifier inside its
# argument, and an argument whose body is not a proposition: the first two have values, the last
# is refused by typing before evaluation.
define quantified_closures() : Bool * Bool * Bool * Bool !{} =
    let m <- model()
    let x = C.Lambda.Term.var(0)
    let y = C.Lambda.Term.var(1)
    let ada_awake = C.App(C.Const("not"), C.App(C.Const("sleep"), C.Const("ada")))
    let body = C.App(C.Const("not"), C.App(C.App(C.Const("and"), C.App(C.Const("sleep"), x)), ada_awake))
    let direct = C.App(C.Const("every"), C.Lam(C.Omitted, body))
    let through = C.App(C.Lam(C.Omitted, C.App(C.Const("every"), x)), C.Lam(C.Omitted, body))
    let inner = C.App(C.Const("not"), C.App(C.App(C.Const("and"), C.App(C.Const("sleep"), y)), C.App(C.Const("not"), C.App(C.Const("sleep"), x))))
    let nested = C.App(C.Const("every"), C.Lam(C.Omitted, C.App(C.Const("every"), C.Lam(C.Omitted, inner))))
    let identity = C.App(C.Const("every"), C.Lam(C.Omitted, x))
    let expected <- mask(true, false, true)
    let nowhere <- mask(false, false, false)
    let one <- value_is(direct, expected)
    let two <- value_is(through, expected)
    let three <- value_is(nested, nowhere)
    let refused <- HOL.value(m, identity)
    case refused
        D.Err(IllTyped(_)) =>
            return (one, two, three, true)
        _ =>
            return (one, two, three, false)

test "the quantifier evaluates the closures it is given and typing refuses the rest" =
    expect quantified_closures() == (true, true, true, true)

test "a constant whose denotation does not fit its type gives no value" =
    expect each_refusal() == (true, true, true, true, true, true, true, true, true)
    expect mistyped_no_value()

test "consequence in the model" =
    expect consequence_in_model() == (true, true, true)

test "a conjunction true at some world entails its conjuncts" =
    expect conjunction_elimination() == (true, true, true)

test "a judgment without a value is undecided, not refuted" =
    expect no_value_is_undecided()
```

## References

- Church, A. (1940). A formulation of the simple theory of types. *Journal of Symbolic Logic*, 5(2), 56–68. [doi:10.2307/2266170](https://doi.org/10.2307/2266170)

## Package references

- Church, A. (1940). A formulation of the simple theory of types. *Journal of Symbolic Logic*, 5(2), 56–68. [doi:10.2307/2266170](https://doi.org/10.2307/2266170)
  Cited in [`higher_order_logic`](higher_order_logic.qvr.md).
- Girard, J.-Y., Lafont, Y., & Taylor, P. (1989). *Proofs and Types*. Cambridge University Press. [paultaylor.eu/stable/prot.pdf](https://www.paultaylor.eu/stable/prot.pdf)
  Cited in [`higher_order_logic.denotations`](higher_order_logic/denotations.qvr.md).
- Tait, W. W. (1967). Intensional interpretations of functionals of finite type I. *Journal of Symbolic Logic*, 32(2), 198–212. [doi:10.2307/2271658](https://doi.org/10.2307/2271658)
  Cited in [`higher_order_logic.denotations`](higher_order_logic/denotations.qvr.md).
