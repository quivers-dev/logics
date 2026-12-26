---
title: "Models, consequence, and soundness"
description: "Satisfaction with a third outcome for judgments without value, consequence over a finite class of models, and checkers for agreement, soundness, and completeness of search."
---

A program that compares what a logic proves with what holds in its models needs a fixed interface to those models, in which formulas take values and judgments are satisfied or not. This module gives the signatures for models and satisfaction, builds an entailment from a finite class of models, and gives checkers that compare a logic's search with its checker and with a list of its models.

The module uses the judgments of [`logic.judgments`](judgments.qvr.md) and the findings of [`logic.laws`](laws.qvr.md).

## Models

`Models` gives the value $[\![A]\!]_M$ of a formula $A$ in a model $M$, of a type the logic chooses. `Satisfaction` says whether a judgment holds in a model. A model need not give every formula a value: higher-order logic, for instance, has no value for a term with a constant that the model does not interpret. Satisfaction thus has the three outcomes of `Status`, and a judgment with no value in a model is not a counterexample to any law in that model.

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
                Valid =>
                    let status <- S.satisfies(m, premises, conclusion)
                    case status
                        Unsatisfied =>
                            return Countermodel(m)
                        NoValue =>
                            return Unvalued(m)
                        Satisfied =>
                            return found
                Unvalued(_) =>
                    let status <- S.satisfies(m, premises, conclusion)
                    case status
                        Unsatisfied =>
                            return Countermodel(m)
                        NoValue =>
                            return found
                        Satisfied =>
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

Soundness and completeness are relative to the list of models that the caller passes, and a finding of `Holds` is evidence about the judgments and models given. With an empty list of models every judgment counts as satisfied, so `soundness` passes and `completeness` fails on the first refuted judgment. The [last tests of this module](#consequence-in-two-models) check both of these cases and the treatment of a judgment without a value.

A logic can be sound and incomplete for a class of models. Peirce's law $((a \to b) \to a) \to a$, read as a type of the simply typed lambda calculus, is satisfied in every set model and has no proof. The tests of `lambda_calculus` run `completeness` on that judgment over a list of finite set models and expect it back as the counterexample.

The block below defines `SearchLaws` with its three checkers, `agreement`, `soundness`, and `completeness`.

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
4. The verdicts of $p \vdash q$, $q \vdash p$, and $q \vdash q$ are exclusive.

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

The second block tests the three laws of [`SearchLaws`](#search-against-checking-and-against-models) on a search over the same rows. A search result is a `Lookup`: `At(i)` and `Hint(i)` contain the position `i` of the conclusion among the premises as a proof, `Bare` holds without a proof, `Absent` is refuted, and `Unsearched` neither holds nor is refuted. The checker accepts position `i` when the conclusion is the `i`-th premise. Five searches differ in what they return for a conclusion that is among the premises: `Positions` returns its position, `Shifted` returns the position plus one, `Hinting` returns `Hint` in place of `At`, `Unwitnessed` returns `Bare`, and `Credulous` returns `At(0)` for every nonempty context.

The tests and properties of this block check four groups of observations.

1. Agreement holds for `Positions` on $p, q \vdash p$, $q \vdash p$, and $\vdash p$, and it fails at $p, q \vdash p$ for `Shifted`, `Hinting`, and `Unwitnessed`.
2. Soundness fails for `Credulous` at $p \vdash q$, which is unsatisfied in the first row, and this failure outranks the earlier undecided instance $p \vdash p$. With no models, `Credulous` passes. For `Positions` over both rows, $p \vdash p$ is undecided and $q \vdash q$ passes.
3. Completeness fails at $q \vdash p$ over the first row and with no models. Over both rows, $q \vdash p$ is undecided, since it has no value in the second row and its verdict does not hold. Over the second row alone, $p \vdash p$ passes, since it has no value there and its verdict holds. Over the first row, $\vdash p$ is undecided, since it is satisfied and its verdict neither holds nor is refuted, and $p \vdash q$ is no instance of the law, since it is unsatisfied.
4. As properties checked at every assignment over the names $p$, $q$, and $r$: consequence over the two rows has no counterexample to monotonicity or transitivity and no verdict that both holds and is refuted, and `Positions` agrees with its checker and has no countermodel in the two rows. These properties are stated at the applications of `Laws`, `VerdictLaws`, and `SearchLaws`, since a property in the body of a functor is not run.

```qvr
family Lookup : Type
    constructor At : Int -> Lookup
    constructor Hint : Int -> Lookup
    constructor Bare : Lookup
    constructor Absent : Lookup
    constructor Unsearched : Lookup

signature Picks
    define pick(premises : D.List[String], conclusion : String) : Lookup !{}

# The first position of the conclusion among the premises.
define position(premises : D.List[String], conclusion : String) : D.Option[Int] !{} =
    let n <- D.length[String](premises)
    let positions <- D.range(0, n)
    D.find[Int](at, positions)
where
    define at(i : Int) : Bool !{} =
        let x <- D.nth[String](premises, i)
        named(x, conclusion)

# Whether an optional premise is the given name.
define named(x : D.Option[String], a : String) : Bool !{} =
    case x
        D.Some(y) =>
            return y == a
        D.None =>
            return false

# Search over the rows: a verdict holds when it is `At` or `Bare`, is refuted
# when it is `Absent`, and carries the position of `At` or `Hint` as its
# proof, which the checker accepts when the conclusion is at that position.
module RowSearch(P : Picks)
    export family Formula : Type = Name
    export family Context : Type = D.List[String]
    export family Model : Type = Row
    export family Value : Type = D.Option[Bool]
    export family Verdict : Type = Lookup
    export family Proof : Type = Int
    export define same_formula(a : String, b : String) : Bool !{} =
        return a == b
    export define value(m : D.List[String * Bool], a : String) : D.Option[Bool] !{} =
        truth(m, a)
    export define satisfies(m : D.List[String * Bool], premises : D.List[String], conclusion : String) : Status !{} =
        Rows.satisfies(m, premises, conclusion)
    export define entails(premises : D.List[String], conclusion : String) : Lookup !{} =
        P.pick(premises, conclusion)
    export define holds(v : Lookup) : Bool !{} =
        case v
            At(_) =>
                return true
            Bare =>
                return true
            _ =>
                return false
    export define refuted(v : Lookup) : Bool !{} =
        case v
            Absent =>
                return true
            _ =>
                return false
    export define witness(v : Lookup) : D.Option[Int] !{} =
        case v
            At(i) =>
                return D.Some(i)
            Hint(i) =>
                return D.Some(i)
            _ =>
                return D.None
    export define check(premises : D.List[String], proof : Int, conclusion : String) : Bool !{} =
        let x <- D.nth[String](premises, proof)
        named(x, conclusion)

# The position of the conclusion, `Absent` when it is not a premise, and
# `Unsearched` when there are no premises.
module Positions : Picks
    export define pick(premises : D.List[String], conclusion : String) : Lookup !{} =
        let n <- D.length[String](premises)
        let found <- position(premises, conclusion)
        if n == 0 then
            return Unsearched
        else
            case found
                D.Some(i) =>
                    return At(i)
                D.None =>
                    return Absent

# The position after that of the conclusion.
module Shifted : Picks
    export define pick(premises : D.List[String], conclusion : String) : Lookup !{} =
        let v <- Positions.pick(premises, conclusion)
        case v
            At(i) =>
                return At(i + 1)
            _ =>
                return v

# The position of the conclusion in a verdict that does not hold.
module Hinting : Picks
    export define pick(premises : D.List[String], conclusion : String) : Lookup !{} =
        let v <- Positions.pick(premises, conclusion)
        case v
            At(i) =>
                return Hint(i)
            _ =>
                return v

# A verdict that holds without a position.
module Unwitnessed : Picks
    export define pick(premises : D.List[String], conclusion : String) : Lookup !{} =
        let v <- Positions.pick(premises, conclusion)
        case v
            At(_) =>
                return Bare
            _ =>
                return v

# The first premise, for any conclusion.
module Credulous : Picks
    export define pick(premises : D.List[String], conclusion : String) : Lookup !{} =
        let n <- D.length[String](premises)
        if n == 0 then
            return Unsearched
        else
            return At(0)

module PositionSearch = RowSearch(Positions)
module ShiftedSearch = RowSearch(Shifted)
module HintingSearch = RowSearch(Hinting)
module UnwitnessedSearch = RowSearch(Unwitnessed)
module CredulousSearch = RowSearch(Credulous)
module PositionLaws = SearchLaws(PositionSearch)
module ShiftedLaws = SearchLaws(ShiftedSearch)
module HintingLaws = SearchLaws(HintingSearch)
module UnwitnessedLaws = SearchLaws(UnwitnessedSearch)
module CredulousLaws = SearchLaws(CredulousSearch)

define fails_at(f : Laws.Finding[D.List[String] * String], g : D.List[String], a : String) : Bool !{} =
    case f
        Laws.Fails((h, b)) =>
            let same <- D.List.eq[String](D.eq_string, g, h)
            return same && a == b
        _ =>
            return false

define undecided_at(f : Laws.Finding[D.List[String] * String], g : D.List[String], a : String) : Bool !{} =
    case f
        Laws.Undecided((h, b)) =>
            let same <- D.List.eq[String](D.eq_string, g, h)
            return same && a == b
        _ =>
            return false

define clean_finding(f : Laws.Finding[D.List[String] * String]) : Bool !{} =
    Laws.clean[D.List[String] * String](f)

define first_row() : D.List[String * Bool] !{} =
    return D.Cons(("p", true), D.Cons(("q", false), D.Nil))

define second_row() : D.List[String * Bool] !{} =
    return D.Cons(("q", true), D.Nil)

define both_rows() : D.List[D.List[String * Bool]] !{} =
    TwoRows.members()

define one_row() : D.List[D.List[String * Bool]] !{} =
    let m <- first_row()
    return D.Cons(m, D.Nil)

define no_rows() : D.List[D.List[String * Bool]] !{} =
    return D.Nil

define pq() : D.List[String] !{} =
    return D.Cons("p", D.Cons("q", D.Nil))

define just(a : String) : D.List[String] !{} =
    return D.Cons(a, D.Nil)

define samples() : D.List[D.List[String] * String] !{} =
    let g <- pq()
    let q <- just("q")
    let none = (D.Nil : D.List[String])
    return D.Cons((g, "p"), D.Cons((q, "p"), D.Cons((none, "p"), D.Nil)))

define agreement_cases() : Bool !{} =
    let js <- samples()
    let g <- pq()
    let sound <- PositionLaws.agreement(js)
    let shifted <- ShiftedLaws.agreement(js)
    let hinting <- HintingLaws.agreement(js)
    let bare <- UnwitnessedLaws.agreement(js)
    let a <- clean_finding(sound)
    let b <- fails_at(shifted, g, "p")
    let c <- fails_at(hinting, g, "p")
    let d <- fails_at(bare, g, "p")
    return a && b && c && d

test "agreement rejects a refused witness, a witness without a verdict that holds, and a verdict that holds without a witness" =
    expect agreement_cases()

# p ⊢ q is unsatisfied in the first row, and a countermodel in the second
# list position outranks the earlier p ⊢ p without value.
define unsound() : Bool !{} =
    let p <- just("p")
    let js = D.Cons((p, "p"), D.Cons((p, "q"), D.Nil))
    let ms <- both_rows()
    let found <- CredulousLaws.soundness(js, ms)
    fails_at(found, p, "q")

define sound_without_models() : Bool !{} =
    let p <- just("p")
    let ms <- no_rows()
    let found <- CredulousLaws.soundness(D.Cons((p, "q"), D.Nil), ms)
    clean_finding(found)

# p ⊢ p has no value in the second row, and no row is a countermodel.
define soundness_undecided() : Bool !{} =
    let p <- just("p")
    let ms <- both_rows()
    let found <- PositionLaws.soundness(D.Cons((p, "p"), D.Nil), ms)
    undecided_at(found, p, "p")

define soundness_holds() : Bool !{} =
    let q <- just("q")
    let ms <- both_rows()
    let found <- PositionLaws.soundness(D.Cons((q, "q"), D.Nil), ms)
    clean_finding(found)

test "soundness finds a countermodel, leaves a judgment without value undecided, and passes with no models" =
    expect unsound()
    expect sound_without_models()
    expect soundness_undecided()
    expect soundness_holds()

# q ⊢ p is satisfied in the first row and refuted.
define incomplete() : Bool !{} =
    let q <- just("q")
    let ms <- one_row()
    let found <- PositionLaws.completeness(D.Cons((q, "p"), D.Nil), ms)
    fails_at(found, q, "p")

define incomplete_without_models() : Bool !{} =
    let q <- just("q")
    let ms <- no_rows()
    let found <- PositionLaws.completeness(D.Cons((q, "p"), D.Nil), ms)
    fails_at(found, q, "p")

# q ⊢ p has no value in the second row and its verdict does not hold.
define completeness_unvalued() : Bool !{} =
    let q <- just("q")
    let ms <- both_rows()
    let found <- PositionLaws.completeness(D.Cons((q, "p"), D.Nil), ms)
    undecided_at(found, q, "p")

# p ⊢ p has no value in the second row and its verdict holds.
define completeness_unvalued_holds() : Bool !{} =
    let p <- just("p")
    let m <- second_row()
    let found <- PositionLaws.completeness(D.Cons((p, "p"), D.Nil), D.Cons(m, D.Nil))
    clean_finding(found)

# ⊢ p is satisfied in the first row, and its verdict neither holds nor is
# refuted.
define completeness_unsearched() : Bool !{} =
    let none = (D.Nil : D.List[String])
    let ms <- one_row()
    let found <- PositionLaws.completeness(D.Cons((none, "p"), D.Nil), ms)
    undecided_at(found, none, "p")

# p ⊢ q is unsatisfied in the first row, so its refutation is no
# counterexample.
define completeness_unsatisfied() : Bool !{} =
    let p <- just("p")
    let ms <- one_row()
    let found <- PositionLaws.completeness(D.Cons((p, "q"), D.Nil), ms)
    clean_finding(found)

test "completeness finds a refuted judgment satisfied in every model, and with no models fails on the first refuted one" =
    expect incomplete()
    expect incomplete_without_models()
    expect completeness_unvalued()
    expect completeness_unvalued_holds()
    expect completeness_unsearched()
    expect completeness_unsatisfied()

# The context of the names among p, q and r that the flags select.
define context(p : Bool, q : Bool, r : Bool) : D.List[String] !{} =
    let named = D.Cons((p, "p"), D.Cons((q, "q"), D.Cons((r, "r"), D.Nil)))
    let chosen <- D.filter[Bool * String](selected, named)
    D.List.map[Bool * String, String](name_of, chosen)
where
    define selected(x : Bool * String) : Bool !{} =
        let (on, _) = x
        return on
    define name_of(x : Bool * String) : String !{} =
        let (_, n) = x
        return n

define row_monotone_at(g : D.List[String], a : String, b : String) : Bool !{} =
    let found <- RowLaws.monotonicity(D.Cons((g, a), D.Nil), D.Cons(b, D.Nil))
    let bad <- Laws.failed[D.List[String] * String](found)
    return not bad

define row_transitive_at(outer : D.List[String], a : String, inner : D.List[String], b : String) : Bool !{} =
    let found <- RowLaws.transitivity(D.Cons((outer, a, inner, b), D.Nil))
    let bad <- Laws.failed[D.List[String] * String](found)
    return not bad

define row_exclusive_at(g : D.List[String], a : String) : Bool !{} =
    let v <- RowConsequence.entails(g, a)
    let found <- RowVerdicts.exclusive(D.Cons(v, D.Nil))
    Laws.clean[Survey[D.List[String * Bool]]](found)

define positions_agree_at(g : D.List[String], a : String) : Bool !{} =
    let found <- PositionLaws.agreement(D.Cons((g, a), D.Nil))
    clean_finding(found)

define positions_sound_at(g : D.List[String], a : String) : Bool !{} =
    let ms <- both_rows()
    let found <- PositionLaws.soundness(D.Cons((g, a), D.Nil), ms)
    let bad <- Laws.failed[D.List[String] * String](found)
    return not bad

property "consequence over the two rows has no counterexample to monotonicity" forall (p : Bool, q : Bool, r : Bool, a : String in ["p", "q", "r"], b : String in ["p", "q", "r"]) =
    expect row_monotone_at(context(p, q, r), a, b)

property "consequence over the two rows has no counterexample to transitivity" [limit=1000] forall (p : Bool, q : Bool, r : Bool, p2 : Bool, q2 : Bool, r2 : Bool, a : String in ["p", "q", "r"], b : String in ["p", "q", "r"]) =
    expect row_transitive_at(context(p, q, r), a, context(p2, q2, r2), b)

property "no verdict of consequence over the two rows both holds and is refuted" forall (p : Bool, q : Bool, r : Bool, a : String in ["p", "q", "r"]) =
    expect row_exclusive_at(context(p, q, r), a)

property "search by position agrees with its checker" forall (p : Bool, q : Bool, r : Bool, a : String in ["p", "q", "r"]) =
    expect positions_agree_at(context(p, q, r), a)

property "search by position has no countermodel in the two rows" forall (p : Bool, q : Bool, r : Bool, a : String in ["p", "q", "r"]) =
    expect positions_sound_at(context(p, q, r), a)
```
