---
title: "Models, consequence and soundness"
description: "Satisfaction with a third outcome for judgments without value, consequence over a finite class of models, and checkers for agreement, soundness and completeness of search."
---

Does a judgment hold in every model of a given class, and does a logic's proof search agree with its checker and with its models? A logic may have models, in which formulas take values and judgments are satisfied or not. This module gives the signatures for models and satisfaction, builds an entailment from a finite class of models, and gives checkers that compare a logic's search with its checker and with a list of its models.

The module uses the judgments of [`logic.judgments`](judgments.qvr.md) and the findings of [`logic.laws`](laws.qvr.md).

## Models

`Models` gives the value $[\![A]\!]_M$ of a formula $A$ in a model $M$, of a type the logic chooses. `Satisfaction` says whether a judgment holds in a model. A model need not give every formula a value: higher-order logic, for instance, has no value for a term with a constant that the model does not interpret. Satisfaction thus has the three outcomes of `Status`, and a judgment with no value in a model is not a counterexample to anything in that model.

`ModelClass` is a finite class of models given by the list of its members, and `SoundSearch` combines `Search` from `logic.judgments` with `Satisfaction`. The block below declares the status type and the four signatures.

```qvr
import std.data as D
import logic.judgments as J
import logic.laws as Laws

#! Whether a judgment holds in a model, fails in it, or has no value in it.
export family Status : Type deriving (Eq, Show)
    constructor Satisfied : Status
    constructor Unsatisfied : Status
    constructor NoValue : Status

#! Models and the values formulas take in them.
export signature Models
    include J.Language
    family Model : Type
    family Value : Type
    define value(m : Model, a : Formula) : Value !{}

#! Whether a judgment holds in a model.
export signature Satisfaction
    include Models
    define satisfies(m : Model, premises : Context, conclusion : Formula) : Status !{}

#! A finite class of models, given by its members.
export signature ModelClass
    family Model : Type
    define members() : D.List[Model] !{}

#! Search together with models, for soundness and completeness.
export signature SoundSearch
    include J.Search
    include Satisfaction
```

## Consequence over a class of models

A logic with models and no decision procedure of its own, such as first-order dynamic predicate logic, can still give verdicts relative to a finite class $K$ of models: $\Gamma \vDash_K A$ when $\Gamma \vdash A$ is satisfied in every member of $K$. `Consequence` builds this entailment, and its result matches `Decided`.

Its verdict is `Valid`, `Countermodel(M)` for the first member $M$ in which the judgment is unsatisfied, or `Unvalued(M)` for the first member in which it has no value when no member is a countermodel. The verdict holds only when it is `Valid`, and it is refuted only by a countermodel. Over an empty class every verdict is `Valid`.

The verdict is relative to $K$ and says nothing about models outside the class. `Consequence` folds over the members in the order `members` lists them. It does not evaluate the judgment in the members after a countermodel, and it keeps the first member without a value unless a later member is a countermodel.

```qvr
#! A verdict over a finite class of models.
export family Survey[M : Type] : Type
    constructor Valid : Survey[M]
    constructor Countermodel : M -> Survey[M]
    constructor Unvalued : M -> Survey[M]

#! Semantic consequence over a finite class of models.
export module Consequence(S : Satisfaction, K : ModelClass with family Model = S.Model)
    export family Formula : Type = S.Formula
    export family Context : Type = S.Context
    export family Verdict : Type = Survey[S.Model]

    export define same_formula(a : S.Formula, b : S.Formula) : Bool !{} =
        S.same_formula(a, b)

    export define entails(premises : S.Context, conclusion : S.Formula) : Survey[S.Model] !{} =
        let models <- K.members()
        D.fold_left[S.Model, Survey[S.Model]](step, Valid, models)
    where
        define step(found : Survey[S.Model], m : S.Model) : Survey[S.Model] !{} =
            case found
                Countermodel(_) =>
                    return found
                _ =>
                    let status <- S.satisfies(m, premises, conclusion)
                    case (status, found)
                        (Unsatisfied, _) =>
                            return Countermodel(m)
                        (NoValue, Valid) =>
                            return Unvalued(m)
                        _ =>
                            return found

    export define holds(v : Survey[S.Model]) : Bool !{} =
        case v
            Valid =>
                return true
            _ =>
                return false

    export define refuted(v : Survey[S.Model]) : Bool !{} =
        case v
            Countermodel(_) =>
                return true
            _ =>
                return false
```

## Search against checking, and against models

A logic with search and models can be checked against three further laws.

- *Agreement*: a verdict contains a proof exactly when it holds, and the checker accepts that proof for the judgment.
- *Soundness*: a judgment whose verdict holds is satisfied in every model given. A model with no value for the judgment makes the instance undecided, unless another model given is a countermodel.
- *Completeness*: a judgment satisfied in every model given is not refuted. A verdict that neither holds nor is refuted makes the instance undecided, and so does a judgment that has no value in some model given and no countermodel among them, unless its verdict holds.

Soundness and completeness are relative to the list of models that the caller passes, and a finding of `Holds` is evidence about the judgments and models given. With an empty list of models every judgment counts as satisfied, so `soundness` passes and `completeness` fails on the first refuted judgment.

A logic can be sound and incomplete for a class of models. Peirce's law $((a \to b) \to a) \to a$, read as a type of the simply typed lambda calculus, is satisfied in every set model and has no proof. The tests of `lambda_calculus` run `completeness` on that judgment over a list of finite set models and expect it back as the counterexample.

The block below defines `SearchLaws` with its three checkers, `agreement`, `soundness` and `completeness`.

```qvr
#! Search against its checker, and against models.
export module SearchLaws(E : SoundSearch)
    #! A verdict that carries a proof the checker rejects, or that holds
    #! without carrying a proof.
    export define agreement(judgments : D.List[E.Context * E.Formula]) : Laws.Finding[E.Context * E.Formula] !{} =
        let found <- D.find[E.Context * E.Formula](disagrees, judgments)
        case found
            D.Some(j) =>
                return Laws.Fails(j)
            D.None =>
                return Laws.Holds
    where
        define disagrees(judgment : E.Context * E.Formula) : Bool !{} =
            let (g, a) = judgment
            let v <- E.entails(g, a)
            let yes <- E.holds(v)
            let found <- E.witness(v)
            case found
                D.Some(p) =>
                    let accepted <- E.check(g, p, a)
                    return not (accepted && yes)
                D.None =>
                    return yes

    #! The status of a judgment across the models: unsatisfied if it is
    #! unsatisfied in one, else without value if it has none in one.
    define across(models : D.List[E.Model], g : E.Context, a : E.Formula) : Status !{} =
        D.fold_left[E.Model, Status](step, Satisfied, models)
    where
        define step(found : Status, m : E.Model) : Status !{} =
            case found
                Unsatisfied =>
                    return found
                _ =>
                    let status <- E.satisfies(m, g, a)
                    case status
                        Satisfied =>
                            return found
                        _ =>
                            return status

    #! A judgment whose verdict holds that is unsatisfied in a model.
    export define soundness(judgments : D.List[E.Context * E.Formula], models : D.List[E.Model]) : Laws.Finding[E.Context * E.Formula] !{} =
        D.fold_left[E.Context * E.Formula, Laws.Finding[E.Context * E.Formula]](step, Laws.Holds, judgments)
    where
        define step(found : Laws.Finding[E.Context * E.Formula], judgment : E.Context * E.Formula) : Laws.Finding[E.Context * E.Formula] !{} =
            let done <- Laws.failed[E.Context * E.Formula](found)
            if done then
                return found
            else
                let (g, a) = judgment
                let v <- E.entails(g, a)
                let yes <- E.holds(v)
                if yes then
                    let status <- across(models, g, a)
                    case status
                        Unsatisfied =>
                            return Laws.Fails((g, a))
                        NoValue =>
                            Laws.keep[E.Context * E.Formula](found, Laws.Undecided((g, a)))
                        Satisfied =>
                            return found
                else
                    return found

    #! A judgment satisfied in every model whose verdict is refuted.
    export define completeness(judgments : D.List[E.Context * E.Formula], models : D.List[E.Model]) : Laws.Finding[E.Context * E.Formula] !{} =
        D.fold_left[E.Context * E.Formula, Laws.Finding[E.Context * E.Formula]](step, Laws.Holds, judgments)
    where
        define step(found : Laws.Finding[E.Context * E.Formula], judgment : E.Context * E.Formula) : Laws.Finding[E.Context * E.Formula] !{} =
            let done <- Laws.failed[E.Context * E.Formula](found)
            if done then
                return found
            else
                let (g, a) = judgment
                let v <- E.entails(g, a)
                let yes <- E.holds(v)
                let no <- E.refuted(v)
                let status <- across(models, g, a)
                case status
                    Satisfied =>
                        if no then
                            return Laws.Fails((g, a))
                        else
                            if yes then
                                return found
                            else
                                Laws.keep[E.Context * E.Formula](found, Laws.Undecided((g, a)))
                    NoValue =>
                        if yes then
                            return found
                        else
                            Laws.keep[E.Context * E.Formula](found, Laws.Undecided((g, a)))
                    Unsatisfied =>
                        return found
```

## Consequence in two models

The following block defines a logic whose models are lists of names with a truth value each, so that a name the model does not list has no value in it. When every premise is true, the judgment has the status of its conclusion: satisfied if the conclusion is true, unsatisfied if it is false, and without value if it is unlisted. Otherwise the judgment is satisfied when the first premise that is not true is false and the conclusion has a value, and it has no value in the remaining cases.

The class `TwoRows` has two members: one makes $p$ true and $q$ false, and the other lists only $q$, as true. The tests check four observations about consequence over this class.

1. $p \vdash p$ has no value in the second member, which is thus not a countermodel. The verdict is `Unvalued`, and `reflexivity` returns `Undecided` for $p$.
2. $q \vdash p$ is likewise `Unvalued`, and that verdict neither holds nor is refuted.
3. $p \vdash q$ is unsatisfied in the first member, so its verdict is refuted.
4. The verdicts of $p \vdash q$, $q \vdash p$ and $q \vdash q$ are exclusive.

```qvr
family Name : Type = String
family Row : Type = D.List[String * Bool]

define truth(m : D.List[String * Bool], name : String) : D.Option[Bool] !{} =
    D.lookup[String, Bool](D.eq_string, name, m)

module NameEquality : J.Equality
    export family Formula : Type = Name
    export define same_formula(a : String, b : String) : Bool !{} =
        return a == b

module Rows
    export family Formula : Type = Name
    export family Context : Type = D.List[String]
    export family Model : Type = Row
    export family Value : Type = D.Option[Bool]
    export define same_formula(a : String, b : String) : Bool !{} =
        return a == b
    export define value(m : D.List[String * Bool], a : String) : D.Option[Bool] !{} =
        truth(m, a)
    # Satisfied when some premise is false, unless a premise before it or the
    # conclusion has no value.
    export define satisfies(m : D.List[String * Bool], premises : D.List[String], conclusion : String) : Status !{} =
        let c <- truth(m, conclusion)
        let blocking <- D.find[String](not_true, premises)
        case blocking
            D.None =>
                case c
                    D.Some(true) =>
                        return Satisfied
                    D.Some(false) =>
                        return Unsatisfied
                    D.None =>
                        return NoValue
            D.Some(p) =>
                let v <- truth(m, p)
                case (v, c)
                    (D.Some(false), D.Some(_)) =>
                        return Satisfied
                    _ =>
                        return NoValue
    where
        define not_true(p : String) : Bool !{} =
            let v <- truth(m, p)
            case v
                D.Some(true) =>
                    return false
                _ =>
                    return true

module TwoRows : ModelClass
    export family Model : Type = Row
    export define members() : D.List[D.List[String * Bool]] !{} =
        let first = D.Cons(("p", true), D.Cons(("q", false), D.Nil))
        let second = D.Cons(("q", true), D.Nil)
        return D.Cons(first, D.Cons(second, D.Nil))

module Premises
    module Lists = J.ListContexts(NameEquality)
    export family Formula : Type = Name
    export family Context : Type = D.List[String]
    export define same_formula(a : String, b : String) : Bool !{} =
        return a == b
    export define single(a : String) : D.List[String] !{} =
        Lists.single(a)
    export define weakenings(g : D.List[String], a : String) : D.List[D.List[String]] !{} =
        Lists.weakenings(g, a)
    export define cuts(outer : D.List[String], a : String, inner : D.List[String]) : D.List[D.List[String]] !{} =
        Lists.cuts(outer, a, inner)

module RowConsequence = Consequence(Rows, TwoRows)
module RowLaws = Laws.Laws(RowConsequence, Premises)

define unvalued_is_undecided() : Bool !{} =
    let found <- RowLaws.reflexivity(D.Cons("q", D.Cons("p", D.Nil)))
    case found
        Laws.Undecided("p") =>
            return true
        _ =>
            return false

define countermodel_found() : Bool !{} =
    let v <- RowConsequence.entails(D.Cons("p", D.Nil), "q")
    let no <- RowConsequence.refuted(v)
    let yes <- RowConsequence.holds(v)
    return no && not yes

define unvalued_verdict() : Bool !{} =
    let v <- RowConsequence.entails(D.Cons("q", D.Nil), "p")
    let no <- RowConsequence.refuted(v)
    let yes <- RowConsequence.holds(v)
    case v
        Unvalued(_) =>
            return not no && not yes
        _ =>
            return false

test "a judgment with no value in a model is undecided, not refuted" =
    expect unvalued_is_undecided()
    expect unvalued_verdict()

module RowVerdicts = Laws.VerdictLaws(RowConsequence)

define row_verdicts_exclusive() : Bool !{} =
    let a <- RowConsequence.entails(D.Cons("p", D.Nil), "q")
    let b <- RowConsequence.entails(D.Cons("q", D.Nil), "p")
    let c <- RowConsequence.entails(D.Cons("q", D.Nil), "q")
    let found <- RowVerdicts.exclusive(D.Cons(a, D.Cons(b, D.Cons(c, D.Nil))))
    Laws.clean[Survey[D.List[String * Bool]]](found)

test "a countermodel refutes" =
    expect countermodel_found()

test "no verdict of consequence both holds and is refuted" =
    expect row_verdicts_exclusive()
```
