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

The package states each part as a separate signature, so that a logic supplies the parts it has and no others. It
assumes nothing about the shape of premises, about the values of formulas, or about what a verdict is. The familiar
structural properties of entailment (reflexivity, monotonicity, transitivity) belong to none of these signatures. They
are *laws*, stated once as checkers that a logic may run on itself. The approach follows the general logics of
[Meseguer (1989)](https://doi.org/10.1016/S0049-237X(08)70132-0), without his requirement that entailment be
reflexive, monotone and transitive.

## The parts

The package has four modules, and this one gathers the first three under the name `logic`.

1. [`logic.judgments`](logic/judgments.qvr.md) gives formulas, contexts and verdicts (`Language`, `Entailment`,
   `Verdicts`, `ClassifiedVerdicts`, `VerdictReaders`, `Decided`), the context operations the laws need (`Contexts`, with `ListContexts` for lists of
   premises), and proofs with a checker and a search (`Proofs`, `Search`).
2. [`logic.laws`](logic/laws.qvr.md) gives findings, which keep the first counterexample, undecided instance or refused
   instance, and checkers for exclusive verdicts (`VerdictLaws`) and for reflexivity, monotonicity and transitivity
   (`Laws`).
3. [`logic.models`](logic/models.qvr.md) gives satisfaction with three outcomes (`Status`, `Models`, `Satisfaction`),
   consequence over a finite class of models (`ModelClass`, `Consequence`), and checkers for agreement of search with
   checking and for soundness and completeness relative to given models (`SearchLaws`).
4. [`logic.translation`](logic/translation.qvr.md) gives partial translations between logics and checkers for whether
   they preserve or reflect entailment and preserve proofs.

```qvr
export import logic.judgments
export import logic.laws
export import logic.models
```

## The parts together

A logic that implements the signatures can be checked against every law it is an instance of. The small logic below
has names as formulas and lists of names as contexts, and a judgment holds when its conclusion is among its premises.
Its consequence over one model that makes every name true agrees with it on reflexivity, and its verdicts are
exclusive.

```qvr
import std.data as D
import logic.judgments as Judgments
import logic.laws as LawChecks
import logic.models as ModelChecks

module Names : Judgments.Equality
    export family Formula : Type = String
    export define same_formula(a : String, b : String) : Bool !{} =
        return a == b

module Membership
    module Lists = Judgments.ListContexts(Names)
    export family Formula : Type = String
    export family Context : Type = D.List[String]
    export family Verdict : Type = Bool
    export family Model : Type = Bool
    export family Value : Type = Bool
    export define same_formula(a : String, b : String) : Bool !{} =
        return a == b
    export define entails(premises : D.List[String], conclusion : String) : Bool !{} =
        D.member[String](D.eq_string, conclusion, premises)
    export define holds(v : Bool) : Bool !{} =
        return v
    export define refuted(v : Bool) : Bool !{} =
        return not v
    export define value(m : Bool, a : String) : Bool !{} =
        return m
    export define satisfies(m : Bool, premises : D.List[String], conclusion : String) : ModelChecks.Status !{} =
        if m then
            return ModelChecks.Satisfied
        else
            return ModelChecks.Unsatisfied
    export define single(a : String) : D.List[String] !{} =
        Lists.single(a)
    export define weakenings(g : D.List[String], a : String) : D.List[D.List[String]] !{} =
        Lists.weakenings(g, a)
    export define cuts(outer : D.List[String], a : String, inner : D.List[String]) : D.List[D.List[String]] !{} =
        Lists.cuts(outer, a, inner)

module AllTrue : ModelChecks.ModelClass
    export family Model : Type = Bool
    export define members() : D.List[Bool] !{} =
        return D.Cons(true, D.Nil)

module InModels = ModelChecks.Consequence(Membership, AllTrue)
module DirectLaws = LawChecks.Laws(Membership, Membership)
module ModelLaws = LawChecks.Laws(InModels, Membership)
module DirectVerdicts = LawChecks.VerdictLaws(Membership)

define samples() : D.List[String] !{} =
    return D.Cons("p", D.Cons("q", D.Nil))

define both_reflexive() : Bool !{} =
    let xs <- samples()
    let direct <- DirectLaws.reflexivity(xs)
    let modelled <- ModelLaws.reflexivity(xs)
    let a <- LawChecks.clean[String](direct)
    let b <- LawChecks.clean[String](modelled)
    return a && b

define exclusive() : Bool !{} =
    let p <- Membership.entails(D.Cons("p", D.Nil), "p")
    let q <- Membership.entails(D.Cons("p", D.Nil), "q")
    let found <- DirectVerdicts.exclusive(D.Cons(p, D.Cons(q, D.Nil)))
    LawChecks.clean[Bool](found)

test "the parts combine into checked logics" =
    expect both_reflexive()
    expect exclusive()
```

## Package references

- Meseguer, J. (1989). General logics. In H.-D. Ebbinghaus et al. (Eds.), *Logic Colloquium '87* (Studies in Logic and the Foundations of Mathematics, Vol. 129, pp. 275–329). Elsevier. [doi:10.1016/S0049-237X(08)70132-0](https://doi.org/10.1016/S0049-237X(08)70132-0)
  Cited in [`logic`](logic.qvr.md).
- Moot, R., & Piazza, M. (2001). Linguistic applications of first order intuitionistic linear logic. *Journal of Logic, Language and Information*, 10(2), 211–232. [doi:10.1023/A:1008399708659](https://doi.org/10.1023/A:1008399708659)
  Cited in [`logic.translation`](logic/translation.qvr.md).
