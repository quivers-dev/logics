---
title: "Judgments, verdicts, and proofs"
description: "Signatures for formulas, contexts, verdicts on judgments, context operations, proofs, and proof search, with list contexts as one instance."
---

A program that asks whether some premises entail a conclusion needs a fixed interface to the logic that answers. A judgment $\Gamma \vdash A$ pairs a context $\Gamma$ of premises with a conclusion $A$. This module gives the signatures through which a logic provides its judgments: its formulas and contexts, a verdict on each judgment, the operations on contexts that the structural laws use, and proofs with a checker and a search. Each is a separate signature, and so a logic implements only the ones it has.

The models of a logic are in [`logic.models`](models.qvr.md), and the laws that a logic may be checked against are in [`logic.laws`](laws.qvr.md). Every operation declared here has the empty effect row `!{}`.

## Formulas and judgments

`Language` gives the family of formulas, the family of contexts, and an equality of formulas. The operation `same_formula` specifies which formulas count as equal for that logic.

`Entailment` gives a verdict $v(\Gamma, A)$ on each judgment, of a type the logic chooses. `Verdicts` reads a verdict in two ways: `holds` says whether the verdict asserts the judgment, and `refuted` says whether it denies it. A verdict may do neither, as when a search exhausts its budget, and a law checker then reports the judgment as undecided and does not count it as a counterexample. `Decided` is an entailment whose verdicts can be read in this way.

No verdict may both hold and be refuted, and every law checker relies on this requirement. `Verdicts` states it as the [law](https://quivers.dev/reference/qvr/signatures-and-functors/#laws) `exclusive`, and the compiler checks every module that matches the signature against that law, whether by an ascription or as the argument of a functor. When the type of verdicts is a closed finite type, the check runs at every verdict and decides the law for that logic. Otherwise it runs at generated verdicts, and so it gives evidence for the law and no proof.

The following block declares the four signatures.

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
    equations
        exclusive : holds(v) && refuted(v) = false

#! Entailment with verdicts that can be read.
export signature Decided
    include Entailment
    include Verdicts
```

## Classifying verdicts

A verdict can contain a proof, a countermodel, or the reason a search stopped. `ClassifiedVerdicts` asks a logic for a single classification of each verdict as `Entailed`, `Refuted`, or `Undetermined`, and leaves the evidence in the logic's own verdict type.

`VerdictReaders` takes such a classification and derives `holds` and `refuted` from it, so that the result matches `Verdicts`. Since both predicates read the same classification and a status is exactly one of the three constructors, no verdict read through `VerdictReaders` both holds and is refuted. The [tests](#tests) check this on a classification with three verdicts.

The block below defines the status type, the signature, and the functor.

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

The laws build judgments from given ones, either by adding a premise or by putting a context in place of a premise. How to do so depends on what a context is. Adding a premise to a list means inserting it at some position, while adding one to a tree means making it a sister of some subtree.

`Contexts` gives the three operations that the laws use. `single(a)` is the context of the one premise $a$. `weakenings(g, a)` lists every way of adding the premise $a$ to $\Gamma$. `cuts(g, a, d)` lists every result $\Gamma[\Delta/a]$ of putting $\Delta$ in place of one occurrence of $a$ in $\Gamma$.

```qvr
#! The context operations the structural laws need.
export signature Contexts
    include Language
    define single(a : Formula) : Context !{}
    define weakenings(g : Context, a : Formula) : D.List[Context] !{}
    define cuts(outer : Context, a : Formula, inner : Context) : D.List[Context] !{}
```

`ListContexts` gives these operations for a logic whose contexts are lists. For $\Gamma = a_1 \dots a_n$, `weakenings` lists $a_1 \dots a_i\, a\, a_{i+1} \dots a_n$ for $i = 0, \dots, n$, in that order, and so returns $n + 1$ contexts even when some of them are equal. `cuts(g, a, d)` lists $a_1 \dots a_{i-1}\, \Delta\, a_{i+1} \dots a_n$ for each $i$ with $a_i = a$ under `same_formula`, and returns the empty list when $a$ does not occur in $\Gamma$.

Both operations map over the positions of $\Gamma$ and split it into the premises before and after each position. The block below defines `Equality`, the parameter of `ListContexts`, and then the functor.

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

`Proofs` gives evidence for judgments and a checker for it. The checker takes the judgment along with the proof, since a proof need not record its conclusion or its premises.

`Search` is entailment decided by looking for a proof, and `witness` returns the proof that a verdict contains, if any. A logic whose verdicts come from search keeps the checker separate from the search, so that whether a proof is accepted depends on the checker alone. The signature does not require a witness to pass the checker. `SearchLaws.agreement` in [`logic.models`](models.qvr.md) checks whether it does on a list of judgments.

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

The two properties below check the counts that the definitions of `weakenings` and `cuts` fix, each on 200 generated pairs of a list of strings and a string. The first checks that a context of $n$ premises has $n + 1$ weakenings, each with $n + 1$ premises. The second checks that replacing each occurrence of $a$ by the context $a$ returns $\Gamma$ once for each occurrence.

The properties support these counts for the generated lists and do not check the order of the results. The third test fixes the order on one instance of each operation: the three weakenings of $p, q$ by $r$, and the two cuts of $r, s$ into $p, q, p$ at $p$.

The last test applies `VerdictReaders` to a type `Ruling` with the constructors `Upheld`, `Overturned`, and `Pending`, which are classified as holding, refuted, and undetermined, respectively. It checks both predicates on each constructor, so that `Upheld` only holds, `Overturned` is only refuted, and `Pending` does neither.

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

family Ruling : Type deriving (Eq, Show)
    constructor Upheld : Ruling
    constructor Overturned : Ruling
    constructor Pending : Ruling

module Rulings : ClassifiedVerdicts
    export family Verdict : Type = Ruling
    export define classify(v : Ruling) : VerdictStatus !{} =
        case v
            Upheld =>
                return Entailed
            Overturned =>
                return Refuted
            Pending =>
                return Undetermined

module RulingReaders = VerdictReaders(Rulings)

test "a classified verdict holds, is refuted, or neither, and never both" =
    expect RulingReaders.holds(Upheld)
    expect not RulingReaders.refuted(Upheld)
    expect not RulingReaders.holds(Overturned)
    expect RulingReaders.refuted(Overturned)
    expect not RulingReaders.holds(Pending)
    expect not RulingReaders.refuted(Pending)
```
