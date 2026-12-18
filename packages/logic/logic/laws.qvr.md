---
title: "Structural laws as checkers"
description: "Findings that keep the first counterexample, undecided instance or refusal, and checkers for exclusive verdicts, reflexivity, monotonicity and transitivity."
---

The familiar structural properties of entailment (reflexivity, monotonicity, transitivity) belong to none of the
signatures of [`logic.judgments`](judgments.qvr.md). They are *laws*, stated once here as checkers that a logic may run
on itself. A logic need not satisfy them: in dynamic predicate logic some formulas do not entail themselves, and a
logic whose verdicts come from a bounded search may leave some judgments undecided. A checker therefore distinguishes
a counterexample from an instance it cannot decide.

## Findings

A law checker takes a list of instances and returns a *finding*. It returns `Fails(x)` for the first instance $x$ that
is a counterexample to the law. If there is none, it returns `Undecided(x)` for the first instance whose verdicts are
neither holding nor refuted, then `Untranslated(x)` for the first instance a translation does not translate, and otherwise
`Holds`. A finding of `Holds` is evidence on the instances given, not a proof of the law.

`keep` combines the finding so far with the finding for one more instance, in that order of precedence. It ranks the
four kinds and keeps the later finding only when its kind ranks higher, so it is associative, and folding it over the
instances from the left gives the first finding of the most severe kind. Each checker below folds it over its
instances with `std.data.fold_left`. The properties at the end of this page check associativity and the precedence on
generated findings.

```qvr
import std.data as D
import logic.judgments as J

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

#! Whether a finding is `Fails`: once one is found, no later instance changes
#! the result.
export define failed[X : Type](f : Finding[X]) : Bool !{} =
    case f
        Fails(_) =>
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

#! The first verdict that both holds and is refuted.
export module VerdictLaws(V : J.Verdicts)
    export define exclusive(verdicts : D.List[V.Verdict]) : Finding[V.Verdict] !{} =
        let found <- D.find[V.Verdict](both, verdicts)
        case found
            D.Some(v) =>
                return Fails(v)
            D.None =>
                return Holds
    where
        define both(v : V.Verdict) : Bool !{} =
            let yes <- V.holds(v)
            let no <- V.refuted(v)
            return yes && no
```

`read_verdict` gives `Holds` for a verdict that holds, whether or not it is also refuted. That is why the checkers
need the requirement that no verdict does both, which `VerdictLaws.exclusive` checks. A checker skips the instances
after a counterexample, since no later finding outranks it.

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
since a logic may get them from different places: dynamic predicate logic gets its entailment from `Consequence` in
[`logic.models`](models.qvr.md) and its contexts from `ListContexts`.

```qvr
#! The structural laws of entailment, as checkers.
export module Laws(E : J.Decided, C : J.Contexts with family Formula = E.Formula with family Context = E.Context)
    define judge(g : E.Context, a : E.Formula) : Finding[E.Context * E.Formula] !{} =
        let v <- E.entails(g, a)
        let yes <- E.holds(v)
        let no <- E.refuted(v)
        read_verdict[E.Context * E.Formula](yes, no, (g, a))

    # Whether every context of `options` entails `b`.
    define all_hold(options : D.List[E.Context], b : E.Formula) : Finding[E.Context * E.Formula] !{} =
        D.fold_left[E.Context, Finding[E.Context * E.Formula]](step, Holds, options)
    where
        define step(found : Finding[E.Context * E.Formula], g : E.Context) : Finding[E.Context * E.Formula] !{} =
            let done <- failed[E.Context * E.Formula](found)
            if done then
                return found
            else
                let here <- judge(g, b)
                keep[E.Context * E.Formula](found, here)

    #! A sample that does not entail itself.
    export define reflexivity(samples : D.List[E.Formula]) : Finding[E.Formula] !{} =
        D.fold_left[E.Formula, Finding[E.Formula]](step, Holds, samples)
    where
        define step(found : Finding[E.Formula], a : E.Formula) : Finding[E.Formula] !{} =
            let done <- failed[E.Formula](found)
            if done then
                return found
            else
                let g <- C.single(a)
                let v <- E.entails(g, a)
                let yes <- E.holds(v)
                let no <- E.refuted(v)
                let here <- read_verdict[E.Formula](yes, no, a)
                keep[E.Formula](found, here)

    #! A judgment that holds and a weakening of it that is refuted.
    export define monotonicity(judgments : D.List[E.Context * E.Formula], extras : D.List[E.Formula]) : Finding[E.Context * E.Formula] !{} =
        D.fold_left[E.Context * E.Formula, Finding[E.Context * E.Formula]](step, Holds, judgments)
    where
        define step(found : Finding[E.Context * E.Formula], judgment : E.Context * E.Formula) : Finding[E.Context * E.Formula] !{} =
            let done <- failed[E.Context * E.Formula](found)
            if done then
                return found
            else
                let (g, b) = judgment
                let v <- E.entails(g, b)
                let yes <- E.holds(v)
                let no <- E.refuted(v)
                if yes then
                    let here <- weaken_all(g, b)
                    keep[E.Context * E.Formula](found, here)
                else
                    if no then
                        return found
                    else
                        keep[E.Context * E.Formula](found, Undecided((g, b)))
        define weaken_all(g : E.Context, b : E.Formula) : Finding[E.Context * E.Formula] !{} =
            D.fold_left[E.Formula, Finding[E.Context * E.Formula]](weaken, Holds, extras)
        where
            define weaken(found : Finding[E.Context * E.Formula], a : E.Formula) : Finding[E.Context * E.Formula] !{} =
                let done <- failed[E.Context * E.Formula](found)
                if done then
                    return found
                else
                    let options <- C.weakenings(g, a)
                    let here <- all_hold(options, b)
                    keep[E.Context * E.Formula](found, here)

    #! Two judgments that hold, and a cut of one into the other that is
    #! refuted.
    export define transitivity(instances : D.List[E.Context * E.Formula * E.Context * E.Formula]) : Finding[E.Context * E.Formula] !{} =
        D.fold_left[E.Context * E.Formula * E.Context * E.Formula, Finding[E.Context * E.Formula]](step, Holds, instances)
    where
        define step(found : Finding[E.Context * E.Formula], instance : E.Context * E.Formula * E.Context * E.Formula) : Finding[E.Context * E.Formula] !{} =
            let done <- failed[E.Context * E.Formula](found)
            if done then
                return found
            else
                let (inner, a, outer, b) = instance
                let first <- judge(inner, a)
                let second <- judge(outer, b)
                case (first, second)
                    (Holds, Holds) =>
                        let options <- C.cuts(outer, a, inner)
                        let here <- all_hold(options, b)
                        keep[E.Context * E.Formula](found, here)
                    (Fails(_), _) =>
                        return found
                    (_, Fails(_)) =>
                        return found
                    (Undecided(x), _) =>
                        keep[E.Context * E.Formula](found, Undecided(x))
                    (_, Undecided(x)) =>
                        keep[E.Context * E.Formula](found, Undecided(x))
                    _ =>
                        return found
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

module NameEquality : J.Equality
    export family Formula : Type = Name
    export define same_formula(a : String, b : String) : Bool !{} =
        return a == b

module Membership
    module Lists = J.ListContexts(NameEquality)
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

define larger(a : Int, b : Int) : Int !{} =
    if a >= b then
        return a
    else
        return b

define associative(a : Finding[Int], b : Finding[Int], c : Finding[Int]) : Bool !{} =
    let ab <- keep[Int](a, b)
    let left <- keep[Int](ab, c)
    let bc <- keep[Int](b, c)
    let right <- keep[Int](a, bc)
    let x <- payload(left)
    let y <- payload(right)
    return x[0] == y[0] && x[1] == y[1]

define higher_rank(a : Finding[Int], b : Finding[Int]) : Bool !{} =
    let (i, _) <- payload(a)
    let (j, _) <- payload(b)
    let kept <- keep[Int](a, b)
    let r <- rank[Int](kept)
    let top <- larger(i, j)
    let k <- payload(kept)
    let first <- payload(a)
    let keeps_first = k[0] == first[0] && k[1] == first[1]
    return r == top && (i < j || keeps_first)

property "keep is associative" [cases=300, seed=1] forall (a : Finding[Int], b : Finding[Int], c : Finding[Int]) =
    expect associative(a, b, c)

property "keep has the higher rank of its arguments and prefers the earlier on a tie" [cases=300, seed=2] forall (a : Finding[Int], b : Finding[Int]) =
    expect higher_rank(a, b)
```

Monotonicity fails for a logic that forgets: if the verdict ignores all premises but the last, then $p \vdash p$ holds
and its weakening $p, q \vdash p$ is refuted. The checker returns that weakening.

```qvr
module LastOnly
    module Lists = J.ListContexts(NameEquality)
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
