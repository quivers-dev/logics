---
title: "Logics and their parts"
description: "Separate signatures for formulas, entailment, proofs, search, and models, with checkers for structural laws, soundness, and completeness."
---

A logic, for this package, is a language of formulas together with whatever of the following it has: a verdict on
each judgment that some premises entail a conclusion, proofs that a checker accepts or rejects, and models in which
formulas take values. Logics differ in which of these they have and in what they assume about each. In the
nonassociative Lambek calculus the premises of a judgment form a tree, and a formula entails itself, while in dynamic
predicate logic the premises are a sequence of updates, and some formulas do not entail themselves. A strong Kleene
formula takes one of three values, a formula of dynamic predicate logic denotes a relation between assignments, and the
verdict of a proof search may be that the search ran out of budget.

This module states each part as a separate signature, so that a logic supplies the parts it has and no others. It assumes nothing about the shape of premises, about the values of formulas, or about what a verdict is. The
familiar structural properties of entailment (reflexivity, monotonicity, transitivity) belong to none of these signatures.
They are *laws*, stated once below as checkers that a logic may run on itself. The approach follows the general logics
of [Meseguer (1989)](https://doi.org/10.1016/S0049-237X(08)70132-0), without his requirement that entailment be
reflexive, monotone and transitive.

## Formulas and judgments

A judgment $\Gamma \vdash A$ pairs a context $\Gamma$ of premises with a conclusion $A$. `Language` gives the two
families and an equality of formulas. A signature cannot require a derived equality of an abstract family, so the
equality is an operation the logic supplies.

`Entailment` gives a verdict $v(\Gamma, A)$ on each judgment, of a type the logic chooses. `Verdicts` reads a verdict
in two ways: whether it says that the judgment holds, and whether it says that it is refuted. A verdict may do neither,
as when a search runs out of budget, and a law checker reports such a judgment as undecided instead of as a
counterexample.

No verdict may both hold and be refuted. Every checker below relies on this requirement. A law of a signature can use
only the signature's own operations, and `Verdicts` has no operation that combines two Booleans, so the requirement
cannot be stated as such a law. `VerdictLaws.exclusive` checks it instead, on the verdicts it is given.

```qvr
import std.data as D

#! Formulas, contexts of premises, and the equality of formulas.
export signature Language
    family Formula : Type
    family Context : Type
    define same_formula(a : Formula, b : Formula) : Bool !{}

#! A verdict on each judgment.
export signature Entailment
    include Language
    family Verdict : Type
    define entails(premises : Context, conclusion : Formula) : Verdict !{}

#! Whether a verdict says that a judgment holds, and whether it says that the
#! judgment is refuted. A verdict may say neither, and must not say both.
export signature Verdicts
    family Verdict : Type
    define holds(v : Verdict) : Bool !{}
    define refuted(v : Verdict) : Bool !{}

#! Entailment with verdicts that can be read.
export signature Decided
    include Entailment
    include Verdicts
```

## Contexts

The laws below build new judgments from given ones, by adding a premise or by putting a context in place of a premise.
How to do so depends on what a context is. Adding a premise to a list means inserting it at some position, and adding
one to a tree means making it a sister of some subtree. `Contexts` gives the three operations the laws need:
`single(a)` is the context $a$ of one premise, `weakenings(g, a)` lists every way of adding the premise $a$ to $\Gamma$,
and `cuts(g, a, d)` lists every result $\Gamma[\Delta/a]$ of putting $\Delta$ in place of one occurrence of $a$ in
$\Gamma$.

```qvr
#! The context operations the structural laws need.
export signature Contexts
    include Language
    define single(a : Formula) : Context !{}
    define weakenings(g : Context, a : Formula) : D.List[Context] !{}
    define cuts(outer : Context, a : Formula, inner : Context) : D.List[Context] !{}
```

For a logic whose contexts are lists, `ListContexts` gives these operations. For $\Gamma = a_1 \dots a_n$,
`weakenings` lists $a_1 \dots a_i\, a\, a_{i+1} \dots a_n$ for $i = 0, \dots, n$, and `cuts(g, a, d)` lists
$a_1 \dots a_{i-1}\, \Delta\, a_{i+1} \dots a_n$ for each $i$ with $a_i = a$. Both recurse on $\Gamma$.

```qvr
#! Formulas with an equality.
export signature Equality
    family Formula : Type
    define same_formula(a : Formula, b : Formula) : Bool !{}

#! The context operations for contexts that are lists of premises.
export module ListContexts(E : Equality)
    export define single(a : E.Formula) : D.List[E.Formula] !{} =
        return D.Cons(a, D.Nil)

    export define weakenings(g : D.List[E.Formula], a : E.Formula) : D.List[D.List[E.Formula]] !{} =
        insert_everywhere(D.Nil, g, a)

    export define cuts(outer : D.List[E.Formula], a : E.Formula, inner : D.List[E.Formula]) : D.List[D.List[E.Formula]] !{} =
        splice_each(D.Nil, outer, a, inner)

    define insert_everywhere(before : D.List[E.Formula], after : D.List[E.Formula], a : E.Formula) : D.List[D.List[E.Formula]] !{} =
        let here <- D.append[E.Formula](before, D.Cons(a, after))
        case after
            D.Nil =>
                return D.Cons(here, D.Nil)
            D.Cons(x, rest) =>
                let longer <- D.append[E.Formula](before, D.Cons(x, D.Nil))
                let more <- insert_everywhere(longer, rest, a)
                return D.Cons(here, more)

    define splice_each(before : D.List[E.Formula], after : D.List[E.Formula], a : E.Formula, inner : D.List[E.Formula]) : D.List[D.List[E.Formula]] !{} =
        case after
            D.Nil =>
                return D.Nil
            D.Cons(x, rest) =>
                let longer <- D.append[E.Formula](before, D.Cons(x, D.Nil))
                let more <- splice_each(longer, rest, a, inner)
                let same <- E.same_formula(x, a)
                if same then
                    let tail <- D.append[E.Formula](inner, rest)
                    let spliced <- D.append[E.Formula](before, tail)
                    return D.Cons(spliced, more)
                else
                    return more
```

## Proofs and search

`Proofs` gives evidence for judgments and a checker for it. A proof is checked against the judgment it is offered for,
since a proof need not record its conclusion or its premises. `Search` is entailment decided by looking for a proof:
`witness` returns the proof a verdict carries, if any. A logic whose verdicts come from search keeps the checker
separate from the search, so that whether a proof is accepted depends on the checker alone.

```qvr
#! Evidence for judgments, checked against them.
export signature Proofs
    include Language
    family Proof : Type
    define check(premises : Context, proof : Proof, conclusion : Formula) : Bool !{}

#! Entailment decided by looking for a proof: a verdict may carry one.
export signature Search
    include Proofs
    include Decided
    define witness(v : Verdict) : D.Option[Proof] !{}
```

## Models

`Models` gives the value $[\![A]\!]_M$ of a formula in a model, of a type the logic chooses. `Satisfaction` says
whether a judgment holds in a model. A model need not give every formula a value. Higher-order logic, for instance,
has no value for a term with a constant the model does not interpret. Satisfaction thus has three outcomes, and a
judgment with no value in a model is not a counterexample to anything in that model.

```qvr
#! Whether a judgment holds in a model, fails in it, or has no value in it.
export family Status : Type deriving (Eq, Show)
    constructor Satisfied : Status
    constructor Unsatisfied : Status
    constructor NoValue : Status

#! Models and the values formulas take in them.
export signature Models
    include Language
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
    include Search
    include Satisfaction
```

A logic with models and no decision procedure of its own, such as first-order dynamic predicate logic, can still give
verdicts relative to a finite class $K$ of models: $\Gamma \vDash_K A$ when $\Gamma \vdash A$ is satisfied in every
member of $K$. `Consequence` builds this entailment. Its verdict is `Valid`, `Countermodel(M)` for the first
member $M$ in which the judgment is unsatisfied, or `Unvalued(M)` for the first member in which it has no value when no
member is a countermodel. The verdict holds only when it is `Valid`, and it is refuted only by a countermodel. The
verdict is relative to $K$: it says nothing about models outside the class.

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
        survey(models, premises, conclusion, D.None)

    define survey(models : D.List[S.Model], g : S.Context, a : S.Formula, gap : D.Option[S.Model]) : Survey[S.Model] !{} =
        case models
            D.Nil =>
                case gap
                    D.Some(m) =>
                        return Unvalued(m)
                    D.None =>
                        return Valid
            D.Cons(m, rest) =>
                let status <- S.satisfies(m, g, a)
                case status
                    Satisfied =>
                        survey(rest, g, a, gap)
                    Unsatisfied =>
                        return Countermodel(m)
                    NoValue =>
                        case gap
                            D.Some(_) =>
                                survey(rest, g, a, gap)
                            D.None =>
                                survey(rest, g, a, D.Some(m))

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

## Findings

A law checker takes a list of instances and returns a *finding*. It returns `Fails(x)` for the first instance $x$ that
is a counterexample to the law. If there is none, it returns `Undecided(x)` for the first instance whose verdicts are
neither holding nor refuted, then `Untranslated(x)` for the first instance a translation does not translate, and otherwise
`Holds`. A finding of `Holds` is evidence on the instances given, not a proof of the law.

`keep` combines the finding so far with the finding for one more instance, in that order of precedence. Each checker
below folds it over its instances, so that each recurses on its list of instances.

```qvr
#! The outcome of checking a law on a list of instances.
export family Finding[X : Type] : Type
    constructor Holds : Finding[X]
    constructor Fails : X -> Finding[X]
    constructor Undecided : X -> Finding[X]
    constructor Untranslated : X -> Finding[X]

define rank[X : Type](f : Finding[X]) : Int !{} =
    case f
        Holds =>
            return 0
        Untranslated(_) =>
            return 1
        Undecided(_) =>
            return 2
        Fails(_) =>
            return 3

#! The finding of more severe kind; the earlier one when they are of one kind.
export define keep[X : Type](earlier : Finding[X], later : Finding[X]) : Finding[X] !{} =
    let i <- rank[X](earlier)
    let j <- rank[X](later)
    if j > i then
        return later
    else
        return earlier

#! Whether a finding is `Holds`.
export define clean[X : Type](f : Finding[X]) : Bool !{} =
    case f
        Holds =>
            return true
        _ =>
            return false

#! The finding for one instance from a verdict: holds, refuted, or neither.
define read_verdict[X : Type](holds : Bool, refuted : Bool, x : X) : Finding[X] !{} =
    if holds then
        return Holds
    else
        if refuted then
            return Fails(x)
        else
            return Undecided(x)

#! A verdict that both holds and is refuted.
export module VerdictLaws(V : Verdicts)
    export define exclusive(verdicts : D.List[V.Verdict]) : Finding[V.Verdict] !{} =
        case verdicts
            D.Nil =>
                return Holds
            D.Cons(v, rest) =>
                let yes <- V.holds(v)
                let no <- V.refuted(v)
                if yes && no then
                    return Fails(v)
                else
                    exclusive(rest)
```

`read_verdict` gives `Holds` for a verdict that holds, whether or not it is also refuted. That is why the checkers
need the requirement that no verdict does both, which `VerdictLaws.exclusive` checks.

## Structural laws

Let $v$ be the verdicts of a logic, and say that $\Gamma \vdash A$ holds, is refuted, or is undecided as $v(\Gamma, A)$
is. We check three laws.

- *Reflexivity*: $A \vdash A$ for each sample formula $A$. A sample whose judgment is refuted fails the law.
- *Monotonicity*: if $\Gamma \vdash B$, then $\Gamma' \vdash B$ for every weakening $\Gamma'$ of $\Gamma$ by an extra
  formula. A refuted weakening of a judgment that holds fails the law. A judgment that is refuted is no instance of the
  law, and one that is undecided makes the instance undecided.
- *Transitivity*: if $\Delta \vdash A$ and $\Gamma \vdash B$, then $\Gamma[\Delta/A] \vdash B$ for every cut of
  $\Delta$ into an occurrence of $A$ in $\Gamma$. An instance is given as $(\Delta, A, \Gamma, B)$.

`Laws` takes the entailment and the context operations as separate parameters that share their formulas and contexts,
since a logic may get them from different places: dynamic predicate logic gets its entailment from `Consequence` and
its contexts from `ListContexts`.

```qvr
#! The structural laws of entailment, as checkers.
export module Laws(E : Decided, C : Contexts with family Formula = E.Formula with family Context = E.Context)
    define judge(g : E.Context, a : E.Formula) : Finding[E.Context * E.Formula] !{} =
        let v <- E.entails(g, a)
        let yes <- E.holds(v)
        let no <- E.refuted(v)
        read_verdict[E.Context * E.Formula](yes, no, (g, a))

    #! A sample that does not entail itself.
    export define reflexivity(samples : D.List[E.Formula]) : Finding[E.Formula] !{} =
        each(samples, Holds)
    where
        define each(rest : D.List[E.Formula], found : Finding[E.Formula]) : Finding[E.Formula] !{} =
            case rest
                D.Nil =>
                    return found
                D.Cons(a, more) =>
                    let g <- C.single(a)
                    let v <- E.entails(g, a)
                    let yes <- E.holds(v)
                    let no <- E.refuted(v)
                    let here <- read_verdict[E.Formula](yes, no, a)
                    case here
                        Fails(_) =>
                            return here
                        _ =>
                            let next <- keep[E.Formula](found, here)
                            each(more, next)

    #! A judgment that holds and a weakening of it that is refuted.
    export define monotonicity(judgments : D.List[E.Context * E.Formula], extras : D.List[E.Formula]) : Finding[E.Context * E.Formula] !{} =
        each(judgments, Holds)
    where
        define each(rest : D.List[E.Context * E.Formula], found : Finding[E.Context * E.Formula]) : Finding[E.Context * E.Formula] !{} =
            case rest
                D.Nil =>
                    return found
                D.Cons((g, b), more) =>
                    let v <- E.entails(g, b)
                    let yes <- E.holds(v)
                    let no <- E.refuted(v)
                    if yes then
                        let here <- weaken_all(g, b, extras, Holds)
                        case here
                            Fails(_) =>
                                return here
                            _ =>
                                let next <- keep[E.Context * E.Formula](found, here)
                                each(more, next)
                    else
                        if no then
                            each(more, found)
                        else
                            let next <- keep[E.Context * E.Formula](found, Undecided((g, b)))
                            each(more, next)

    define weaken_all(g : E.Context, b : E.Formula, extras : D.List[E.Formula], found : Finding[E.Context * E.Formula]) : Finding[E.Context * E.Formula] !{} =
        case extras
            D.Nil =>
                return found
            D.Cons(a, rest) =>
                let options <- C.weakenings(g, a)
                let here <- all_hold(options, b, Holds)
                case here
                    Fails(_) =>
                        return here
                    _ =>
                        let next <- keep[E.Context * E.Formula](found, here)
                        weaken_all(g, b, rest, next)

    define all_hold(options : D.List[E.Context], b : E.Formula, found : Finding[E.Context * E.Formula]) : Finding[E.Context * E.Formula] !{} =
        case options
            D.Nil =>
                return found
            D.Cons(g, rest) =>
                let here <- judge(g, b)
                case here
                    Fails(_) =>
                        return here
                    _ =>
                        let next <- keep[E.Context * E.Formula](found, here)
                        all_hold(rest, b, next)

    #! Two judgments that hold, and a cut of one into the other that is
    #! refuted.
    export define transitivity(instances : D.List[E.Context * E.Formula * E.Context * E.Formula]) : Finding[E.Context * E.Formula] !{} =
        each(instances, Holds)
    where
        define each(rest : D.List[E.Context * E.Formula * E.Context * E.Formula], found : Finding[E.Context * E.Formula]) : Finding[E.Context * E.Formula] !{} =
            case rest
                D.Nil =>
                    return found
                D.Cons((inner, a, outer, b), more) =>
                    let first <- judge(inner, a)
                    let second <- judge(outer, b)
                    case (first, second)
                        (Holds, Holds) =>
                            let options <- C.cuts(outer, a, inner)
                            let here <- all_hold(options, b, Holds)
                            case here
                                Fails(_) =>
                                    return here
                                _ =>
                                    let next <- keep[E.Context * E.Formula](found, here)
                                    each(more, next)
                        (Fails(_), _) =>
                            each(more, found)
                        (_, Fails(_)) =>
                            each(more, found)
                        (Undecided(x), _) =>
                            let next <- keep[E.Context * E.Formula](found, Undecided(x))
                            each(more, next)
                        (_, Undecided(x)) =>
                            let next <- keep[E.Context * E.Formula](found, Undecided(x))
                            each(more, next)
                        _ =>
                            each(more, found)
```

## Search against checking, and against models

A logic with search and models can be checked against three further laws.

- *Agreement*: a verdict carries a proof exactly when it holds, and the checker accepts that proof for the judgment.
- *Soundness*: a judgment whose verdict holds is satisfied in every model given. A model with no value for the
  judgment makes the instance undecided.
- *Completeness*: a judgment satisfied in every model given is not refuted. A verdict that is neither holding nor
  refuted makes the instance undecided.

Soundness and completeness are relative to the models given. Peirce's law holds in every set model of the simply typed
lambda calculus and has no proof, so set models are sound and incomplete for it, and `completeness` returns that
judgment.

```qvr
#! Search against its checker, and against models.
export module SearchLaws(E : SoundSearch)
    #! A verdict that carries a proof the checker rejects, or that holds
    #! without carrying a proof.
    export define agreement(judgments : D.List[E.Context * E.Formula]) : Finding[E.Context * E.Formula] !{} =
        case judgments
            D.Nil =>
                return Holds
            D.Cons((g, a), rest) =>
                let v <- E.entails(g, a)
                let yes <- E.holds(v)
                let found <- E.witness(v)
                case found
                    D.Some(p) =>
                        let accepted <- E.check(g, p, a)
                        if accepted && yes then
                            agreement(rest)
                        else
                            return Fails((g, a))
                    D.None =>
                        if yes then
                            return Fails((g, a))
                        else
                            agreement(rest)

    #! The status of a judgment across the models: unsatisfied if it is
    #! unsatisfied in one, else without value if it has none in one.
    define across(models : D.List[E.Model], g : E.Context, a : E.Formula, gap : Bool) : Status !{} =
        case models
            D.Nil =>
                if gap then
                    return NoValue
                else
                    return Satisfied
            D.Cons(m, rest) =>
                let status <- E.satisfies(m, g, a)
                case status
                    Unsatisfied =>
                        return Unsatisfied
                    NoValue =>
                        across(rest, g, a, true)
                    Satisfied =>
                        across(rest, g, a, gap)

    #! A judgment whose verdict holds that is unsatisfied in a model.
    export define soundness(judgments : D.List[E.Context * E.Formula], models : D.List[E.Model]) : Finding[E.Context * E.Formula] !{} =
        each(judgments, Holds)
    where
        define each(rest : D.List[E.Context * E.Formula], found : Finding[E.Context * E.Formula]) : Finding[E.Context * E.Formula] !{} =
            case rest
                D.Nil =>
                    return found
                D.Cons((g, a), more) =>
                    let v <- E.entails(g, a)
                    let yes <- E.holds(v)
                    if yes then
                        let status <- across(models, g, a, false)
                        case status
                            Unsatisfied =>
                                return Fails((g, a))
                            NoValue =>
                                let next <- keep[E.Context * E.Formula](found, Undecided((g, a)))
                                each(more, next)
                            Satisfied =>
                                each(more, found)
                    else
                        each(more, found)

    #! A judgment satisfied in every model whose verdict is refuted.
    export define completeness(judgments : D.List[E.Context * E.Formula], models : D.List[E.Model]) : Finding[E.Context * E.Formula] !{} =
        each(judgments, Holds)
    where
        define each(rest : D.List[E.Context * E.Formula], found : Finding[E.Context * E.Formula]) : Finding[E.Context * E.Formula] !{} =
            case rest
                D.Nil =>
                    return found
                D.Cons((g, a), more) =>
                    let v <- E.entails(g, a)
                    let yes <- E.holds(v)
                    let no <- E.refuted(v)
                    let status <- across(models, g, a, false)
                    case status
                        Satisfied =>
                            if no then
                                return Fails((g, a))
                            else
                                if yes then
                                    each(more, found)
                                else
                                    let next <- keep[E.Context * E.Formula](found, Undecided((g, a)))
                                    each(more, next)
                        NoValue =>
                            if yes then
                                each(more, found)
                            else
                                let next <- keep[E.Context * E.Formula](found, Undecided((g, a)))
                                each(more, next)
                        Unsatisfied =>
                            each(more, found)
```

## A small logic for the laws

The checkers can be seen at work on a logic of three verdicts. Formulas are names, a context is a list of names, and
the verdict is `Yes` when the conclusion is among the premises, `Unknown` when there are no premises, and `No`
otherwise. The logic is reflexive and monotone, and its transitivity depends on the empty context: $p \vdash p$ and
$\vdash p$ is undecided, so the cut of the empty context into $p \vdash p$ is undecided, not a counterexample.

```qvr
family Answer : Type deriving (Eq, Show)
    constructor Yes : Answer
    constructor No : Answer
    constructor Unknown : Answer

family Name : Type = String

module NameEquality : Equality
    export family Formula : Type = Name
    export define same_formula(a : String, b : String) : Bool !{} =
        return a == b

module Membership
    module Lists = ListContexts(NameEquality)
    export family Formula : Type = Name
    export family Context : Type = D.List[String]
    export family Verdict : Type = Answer
    export define same_formula(a : String, b : String) : Bool !{} =
        return a == b
    export define entails(premises : D.List[String], conclusion : String) : Answer !{} =
        case premises
            D.Nil =>
                return Unknown
            _ =>
                let found <- D.member[String](D.eq_string, conclusion, premises)
                if found then
                    return Yes
                else
                    return No
    export define holds(v : Answer) : Bool !{} =
        return v == Yes
    export define refuted(v : Answer) : Bool !{} =
        return v == No
    export define single(a : String) : D.List[String] !{} =
        Lists.single(a)
    export define weakenings(g : D.List[String], a : String) : D.List[D.List[String]] !{} =
        Lists.weakenings(g, a)
    export define cuts(outer : D.List[String], a : String, inner : D.List[String]) : D.List[D.List[String]] !{} =
        Lists.cuts(outer, a, inner)

module MembershipLaws = Laws(Membership, Membership)

define reflexive() : Bool !{} =
    let found <- MembershipLaws.reflexivity(D.Cons("p", D.Cons("q", D.Nil)))
    clean[String](found)

define monotone() : Bool !{} =
    let judgments = D.Cons((D.Cons("p", D.Nil), "p"), D.Cons((D.Cons("p", D.Nil), "q"), D.Nil))
    let found <- MembershipLaws.monotonicity(judgments, D.Cons("r", D.Nil))
    clean[D.List[String] * String](found)

# The cut of the empty context into p ⊢ p has an undecided premise, ⊢ p.
define undecided_cut() : Bool !{} =
    let none = (D.Nil : D.List[String])
    let instances = D.Cons((none, "p", D.Cons("p", D.Nil), "p"), D.Nil)
    let found <- MembershipLaws.transitivity(instances)
    case found
        Undecided((D.Nil, "p")) =>
            return true
        _ =>
            return false

# ⊢ p is undecided, so its weakenings are not checked against it.
define undecided_base() : Bool !{} =
    let none = (D.Nil : D.List[String])
    let judgments = D.Cons((none, "p"), D.Cons((D.Cons("p", D.Nil), "p"), D.Nil))
    let found <- MembershipLaws.monotonicity(judgments, D.Cons("r", D.Nil))
    case found
        Undecided((D.Nil, "p")) =>
            return true
        _ =>
            return false

test "the membership logic is reflexive and monotone on its samples" =
    expect reflexive()
    expect monotone()

test "an undecided premise makes a cut undecided, not a counterexample" =
    expect undecided_cut()

test "an undecided judgment is not a counterexample to monotonicity" =
    expect undecided_base()

define payload(f : Finding[Int]) : Int * Int !{} =
    let r <- rank[Int](f)
    case f
        Holds =>
            return (r, 0)
        Fails(x) =>
            return (r, x)
        Undecided(x) =>
            return (r, x)
        Untranslated(x) =>
            return (r, x)

define kept(a : Finding[Int], b : Finding[Int]) : Int * Int !{} =
    let f <- keep[Int](a, b)
    payload(f)

test "a later failure outranks an earlier undecided instance" =
    expect kept(Undecided(1), Fails(2)) == (3, 2)
    expect kept(Fails(1), Undecided(2)) == (3, 1)
    expect kept(Untranslated(1), Undecided(2)) == (2, 2)
    expect kept(Undecided(1), Untranslated(2)) == (2, 1)
    expect kept(Holds, Untranslated(2)) == (1, 2)
    expect kept(Undecided(1), Undecided(2)) == (2, 1)
```

Monotonicity fails for a logic that forgets: if the verdict ignores all premises but the last, then $p \vdash p$ holds
and its weakening $p, q \vdash p$ is refuted. The checker returns that weakening.

```qvr
module LastOnly
    module Lists = ListContexts(NameEquality)
    export family Formula : Type = Name
    export family Context : Type = D.List[String]
    export family Verdict : Type = Answer
    export define same_formula(a : String, b : String) : Bool !{} =
        return a == b
    export define entails(premises : D.List[String], conclusion : String) : Answer !{} =
        let reversed <- D.reverse[String](premises)
        case reversed
            D.Nil =>
                return Unknown
            D.Cons(last, _) =>
                if last == conclusion then
                    return Yes
                else
                    return No
    export define holds(v : Answer) : Bool !{} =
        return v == Yes
    export define refuted(v : Answer) : Bool !{} =
        return v == No
    export define single(a : String) : D.List[String] !{} =
        Lists.single(a)
    export define weakenings(g : D.List[String], a : String) : D.List[D.List[String]] !{} =
        Lists.weakenings(g, a)
    export define cuts(outer : D.List[String], a : String, inner : D.List[String]) : D.List[D.List[String]] !{} =
        Lists.cuts(outer, a, inner)

module LastOnlyLaws = Laws(LastOnly, LastOnly)

define forgets() : Bool !{} =
    let judgments = D.Cons((D.Cons("p", D.Nil), "p"), D.Nil)
    let found <- LastOnlyLaws.monotonicity(judgments, D.Cons("q", D.Nil))
    case found
        Fails((D.Cons("p", D.Cons("q", D.Nil)), "p")) =>
            return true
        _ =>
            return false

test "a logic that reads only the last premise is not monotone" =
    expect forgets()
```

`VerdictLaws.exclusive` accepts the three answers of these logics, and rejects a reading of them in which `Unknown`
both holds and is refuted.

```qvr
module Careless
    export family Verdict : Type = Answer
    export define holds(v : Answer) : Bool !{} =
        return v != No
    export define refuted(v : Answer) : Bool !{} =
        return v != Yes

module MembershipVerdicts = VerdictLaws(Membership)
module CarelessVerdicts = VerdictLaws(Careless)

define answers() : D.List[Answer] !{} =
    return D.Cons(Yes, D.Cons(No, D.Cons(Unknown, D.Nil)))

define consistent() : Bool !{} =
    let vs <- answers()
    let found <- MembershipVerdicts.exclusive(vs)
    clean[Answer](found)

define inconsistent() : Bool !{} =
    let vs <- answers()
    let found <- CarelessVerdicts.exclusive(vs)
    case found
        Fails(Unknown) =>
            return true
        _ =>
            return false

test "no verdict of the membership logic both holds and is refuted" =
    expect consistent()

test "a verdict that both holds and is refuted is found" =
    expect inconsistent()
```

## Consequence over a class of models

A model of the following logic is a list of names with a truth value each, and a judgment over a name the model does
not list has no value in it. The judgment $p \vdash p$ is then unvalued in a model that lists only $q$, which is not a
countermodel, so the verdict is `Unvalued` and reflexivity is undecided for $p$, not refuted.

```qvr
family Row : Type = D.List[String * Bool]

define truth(m : D.List[String * Bool], name : String) : D.Option[Bool] !{} =
    case m
        D.Nil =>
            return D.None
        D.Cons((n, v), rest) =>
            if n == name then
                return D.Some(v)
            else
                truth(rest, name)

module Rows
    export family Formula : Type = Name
    export family Context : Type = D.List[String]
    export family Model : Type = Row
    export family Value : Type = D.Option[Bool]
    export define same_formula(a : String, b : String) : Bool !{} =
        return a == b
    export define value(m : D.List[String * Bool], a : String) : D.Option[Bool] !{} =
        truth(m, a)
    export define satisfies(m : D.List[String * Bool], premises : D.List[String], conclusion : String) : Status !{} =
        let c <- truth(m, conclusion)
        all_true(premises, c)
    where
        define all_true(rest : D.List[String], c : D.Option[Bool]) : Status !{} =
            case rest
                D.Nil =>
                    case c
                        D.Some(true) =>
                            return Satisfied
                        D.Some(false) =>
                            return Unsatisfied
                        D.None =>
                            return NoValue
                D.Cons(p, more) =>
                    let v <- truth(m, p)
                    case v
                        D.Some(true) =>
                            all_true(more, c)
                        D.Some(false) =>
                            case c
                                D.None =>
                                    return NoValue
                                _ =>
                                    return Satisfied
                        D.None =>
                            return NoValue

module TwoRows : ModelClass
    export family Model : Type = Row
    export define members() : D.List[D.List[String * Bool]] !{} =
        let first = D.Cons(("p", true), D.Cons(("q", false), D.Nil))
        let second = D.Cons(("q", true), D.Nil)
        return D.Cons(first, D.Cons(second, D.Nil))

module RowConsequence = Consequence(Rows, TwoRows)
module RowLaws = Laws(RowConsequence, Membership)

define unvalued_is_undecided() : Bool !{} =
    let found <- RowLaws.reflexivity(D.Cons("q", D.Cons("p", D.Nil)))
    case found
        Undecided("p") =>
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

module RowVerdicts = VerdictLaws(RowConsequence)

define row_verdicts_exclusive() : Bool !{} =
    let a <- RowConsequence.entails(D.Cons("p", D.Nil), "q")
    let b <- RowConsequence.entails(D.Cons("q", D.Nil), "p")
    let c <- RowConsequence.entails(D.Cons("q", D.Nil), "q")
    let found <- RowVerdicts.exclusive(D.Cons(a, D.Cons(b, D.Cons(c, D.Nil))))
    clean[Survey[D.List[String * Bool]]](found)

test "a countermodel refutes" =
    expect countermodel_found()

test "no verdict of consequence both holds and is refuted" =
    expect row_verdicts_exclusive()
```
