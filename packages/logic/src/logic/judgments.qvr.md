---
title: "Judgments, verdicts and proofs"
description: "Signatures for formulas, contexts, verdicts on judgments, context operations, proofs and proof search, with list contexts as one instance."
---

A judgment $\Gamma \vdash A$ pairs a context $\Gamma$ of premises with a conclusion $A$. This module gives the
signatures through which a logic supplies its judgments: its formulas and contexts, a verdict on each judgment, the
operations on contexts that the structural laws need, and proofs with a checker and a search. Each part is a separate
signature, so that a logic supplies the parts it has and no others. The models of a logic are in
[`logic.models`](models.qvr.md), and the laws that a logic may be checked against are in [`logic.laws`](laws.qvr.md).

## Formulas and judgments

`Language` gives the two families and an equality of formulas. A signature cannot require a derived equality of an
abstract family, so the equality is an operation the logic supplies.

`Entailment` gives a verdict $v(\Gamma, A)$ on each judgment, of a type the logic chooses. `Verdicts` reads a verdict
in two ways: whether it says that the judgment holds, and whether it says that it is refuted. A verdict may do neither,
as when a search runs out of budget, and a law checker reports such a judgment as undecided instead of as a
counterexample.

No verdict may both hold and be refuted. Every law checker relies on this requirement. A law of a signature can use
only the signature's own operations, and `Verdicts` has no operation that combines two Booleans, so the requirement
cannot be stated as such a law. `VerdictLaws.exclusive` in [`logic.laws`](laws.qvr.md) checks it instead, on the
verdicts it is given.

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

## Classifying verdicts

A verdict can carry a proof, a model, or the reason a search stopped. `ClassifiedVerdicts` gives consumers a single classification while leaving that evidence in the logic's own verdict type. `VerdictReaders` derives the two predicates used by existing entailment consumers. Both predicates inspect the same classification, so their results are exclusive.

```qvr
export family VerdictStatus : Type deriving (Eq, Show)
    constructor Entailed : VerdictStatus
    constructor Refuted : VerdictStatus
    constructor Undetermined : VerdictStatus

export signature ClassifiedVerdicts
    family Verdict : Type
    define classify(v : Verdict) : VerdictStatus !{}

export module VerdictReaders(V : ClassifiedVerdicts)
    export family Verdict : Type = V.Verdict

    export define holds(v : Verdict) : Bool !{} =
        let status <- V.classify(v)
        case status motive => Bool
            Entailed =>
                return true
            _ =>
                return false

    export define refuted(v : Verdict) : Bool !{} =
        let status <- V.classify(v)
        case status motive => Bool
            Refuted =>
                return true
            _ =>
                return false
```

## Contexts

The laws build new judgments from given ones, by adding a premise or by putting a context in place of a premise.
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
$a_1 \dots a_{i-1}\, \Delta\, a_{i+1} \dots a_n$ for each $i$ with $a_i = a$. Both map over the positions of $\Gamma$,
splitting it into the premises before and after each position.

```qvr
#! Formulas with an equality.
export signature Equality
    family Formula : Type
    define same_formula(a : Formula, b : Formula) : Bool !{}

#! The context operations for contexts that are lists of premises.
export module ListContexts(E : Equality)
    export define single(a : E.Formula) : D.List[E.Formula] !{} =
        return D.Cons(a, D.Nil)

    #! The context with `a` inserted before the premise at each position, and
    #! after the last.
    export define weakenings(g : D.List[E.Formula], a : E.Formula) : D.List[D.List[E.Formula]] !{} =
        let n <- D.length[E.Formula](g)
        let positions <- D.range(0, n + 1)
        D.List.map[Int, D.List[E.Formula]](insert, positions)
    where
        define insert(i : Int) : D.List[E.Formula] !{} =
            let before <- D.take[E.Formula](i, g)
            let after <- D.drop[E.Formula](i, g)
            D.append[E.Formula](before, D.Cons(a, after))

    #! The context with `inner` in place of each occurrence of `a`.
    export define cuts(outer : D.List[E.Formula], a : E.Formula, inner : D.List[E.Formula]) : D.List[D.List[E.Formula]] !{} =
        let n <- D.length[E.Formula](outer)
        let positions <- D.range(0, n)
        D.filter_map[Int, D.List[E.Formula]](splice, positions)
    where
        define splice(i : Int) : D.Option[D.List[E.Formula]] !{} =
            let found <- D.nth[E.Formula](outer, i)
            case found
                D.Some(x) =>
                    let same <- E.same_formula(x, a)
                    if same then
                        let before <- D.take[E.Formula](i, outer)
                        let after <- D.drop[E.Formula](i + 1, outer)
                        let rest <- D.append[E.Formula](inner, after)
                        let spliced <- D.append[E.Formula](before, rest)
                        return D.Some(spliced)
                    else
                        return D.None
                D.None =>
                    return D.None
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

## Tests

The properties check the counts that the definitions of `weakenings` and `cuts` fix, on lists of names drawn at
random: a context of $n$ premises has $n + 1$ weakenings, each with $n + 1$ premises, and replacing each occurrence of
$a$ by $a$ itself gives back $\Gamma$ once for each occurrence.

```qvr
module NameEquality : Equality
    export family Formula : Type = String
    export define same_formula(a : String, b : String) : Bool !{} =
        return a == b

module Names = ListContexts(NameEquality)

define occurrences(g : D.List[String], a : String) : Int !{} =
    let found <- D.filter[String](same, g)
    D.length[String](found)
where
    define same(x : String) : Bool !{} =
        return x == a

define weakenings_count(g : D.List[String], a : String) : Bool !{} =
    let ws <- Names.weakenings(g, a)
    let n <- D.length[String](g)
    let k <- D.length[D.List[String]](ws)
    let sized <- D.all[D.List[String]](longer, ws)
    return k == n + 1 && sized
where
    define longer(w : D.List[String]) : Bool !{} =
        let m <- D.length[String](w)
        let n <- D.length[String](g)
        return m == n + 1

define self_cuts(g : D.List[String], a : String) : Bool !{} =
    let one <- Names.single(a)
    let cs <- Names.cuts(g, a, one)
    let k <- D.length[D.List[String]](cs)
    let n <- occurrences(g, a)
    let back <- D.all[D.List[String]](same_context, cs)
    return k == n && back
where
    define same_context(c : D.List[String]) : Bool !{} =
        D.List.eq[String](D.eq_string, c, g)

property "a context of n premises has n + 1 weakenings of n + 1 premises" [cases=200, seed=1, size=5] forall (g : D.List[String], a : String) =
    expect weakenings_count(g, a)

property "cutting a premise into itself gives the context once per occurrence" [cases=200, seed=2, size=5] forall (g : D.List[String], a : String) =
    expect self_cuts(g, a)

test "weakenings and cuts of a two-premise list" =
    expect Names.weakenings(D.Cons("p", D.Cons("q", D.Nil)), "r") == D.Cons(D.Cons("r", D.Cons("p", D.Cons("q", D.Nil))), D.Cons(D.Cons("p", D.Cons("r", D.Cons("q", D.Nil))), D.Cons(D.Cons("p", D.Cons("q", D.Cons("r", D.Nil))), D.Nil)))
    expect Names.cuts(D.Cons("p", D.Cons("q", D.Cons("p", D.Nil))), "p", D.Cons("r", D.Cons("s", D.Nil))) == D.Cons(D.Cons("r", D.Cons("s", D.Cons("q", D.Cons("p", D.Nil)))), D.Cons(D.Cons("p", D.Cons("q", D.Cons("r", D.Cons("s", D.Nil)))), D.Nil))
```
