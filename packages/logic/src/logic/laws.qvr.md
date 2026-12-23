---
title: "Structural laws as checkers"
description: "Findings that keep the first counterexample, undecided instance or refusal, and checkers for exclusive verdicts, reflexivity, monotonicity and transitivity."
---

A client may need to know whether a logic's entailment satisfies the structural laws on the judgments that it uses. Reflexivity, monotonicity and transitivity belong to none of the signatures of [`logic.judgments`](judgments.qvr.md), since a logic need not satisfy them. In dynamic predicate logic some formulas do not entail themselves, and a logic whose verdicts come from a bounded search may leave some judgments undecided.

This module states each law as a checker that a logic may run on a list of instances. A checker distinguishes a counterexample from an instance that it cannot decide, and it reports the first of each.

## Findings

A law checker takes a list of instances and returns a `Finding`. It returns `Fails(x)` for the first instance $x$ that is a counterexample to the law. If there is none, it returns `Undecided(x)` for the first instance whose verdicts neither hold nor are refuted, then `Untranslated(x)` for the first instance that a translation refuses, and otherwise `Holds`. A finding of `Holds` is evidence about the instances given and does not prove the law.

`keep` combines the finding so far with the finding for one more instance. It ranks the four kinds in the order `Holds`, `Untranslated`, `Undecided`, `Fails` and returns the later finding only when its kind ranks strictly higher. It is thus associative, and folding it over the instances from the left gives the first finding of the most severe kind. Each checker below folds it over its instances with `std.data.fold_left`.

`clean` says whether a finding is `Holds`, and `failed` says whether it is `Fails`. The properties at the end of the first test block below check associativity and the precedence of `keep` on generated findings.

The following block defines findings, their combination, and `VerdictLaws`, whose checker `exclusive` returns the first verdict in a list that both holds and is refuted.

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

`read_verdict` gives `Holds` for a verdict that holds, whether or not it is also refuted. The checkers thus depend on the requirement that no verdict does both, which `VerdictLaws.exclusive` checks on the verdicts it is given. A checker does not evaluate the instances after a counterexample, since no later finding outranks it.

## Structural laws

Let $v$ be the verdicts of a logic, and say that $\Gamma \vdash A$ holds, is refuted, or is undecided as $v(\Gamma, A)$ is. `Laws` checks three laws.

- *Reflexivity*: $A \vdash A$ for each sample formula $A$. A sample whose judgment is refuted fails the law, and the finding contains that sample.
- *Monotonicity*: if $\Gamma \vdash B$, then $\Gamma' \vdash B$ for every weakening $\Gamma'$ of $\Gamma$ by an extra formula. A refuted weakening of a judgment that holds fails the law, and the finding contains the weakening. A judgment that is refuted is no instance of the law, and one that is undecided makes the instance undecided.
- *Transitivity*: if $\Delta \vdash A$ and $\Gamma \vdash B$, then $\Gamma[\Delta/A] \vdash B$ for every cut of $\Delta$ into an occurrence of $A$ in $\Gamma$. An instance is given as $(\Delta, A, \Gamma, B)$. A refuted cut of two judgments that hold fails the law, and the finding contains the cut. A pair with a refuted premise is no instance of the law, and otherwise an undecided premise makes the instance undecided.

`Laws` takes the entailment and the context operations as separate parameters that share their formulas and contexts, since a logic may get them from different places. Dynamic predicate logic, for instance, gets its entailment from `Consequence` in [`logic.models`](models.qvr.md) and its contexts from `ListContexts`.

The block below defines the functor and its three checkers, `reflexivity`, `monotonicity` and `transitivity`.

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
                    (Untranslated(x), _) =>
                        keep[E.Context * E.Formula](found, Untranslated(x))
                    (_, Untranslated(x)) =>
                        keep[E.Context * E.Formula](found, Untranslated(x))
```

## A small logic for the laws

The following block runs the checkers on a logic with three verdicts. Formulas are names, a context is a list of names, and the verdict is `Unknown` when there are no premises, `Yes` when the conclusion is among the premises, and `No` otherwise.

On the samples in the tests, this logic is reflexive and monotone. Its transitivity depends on the empty context: $p \vdash p$ holds and $\vdash p$ is undecided, so the instance that cuts the empty context into $p \vdash p$ is undecided and is not reported as a counterexample. Where both judgments hold, the law is checked directly: $q, p \vdash p$ and $p \vdash p$ hold, their cut is again $q, p \vdash p$, and `transitivity` returns `Holds`. Where both judgments hold, the law is checked directly: $q, p \vdash p$ and $p \vdash p$ hold, their cut is again $q, p \vdash p$, and `transitivity` returns `Holds`. Likewise, the undecided judgment $\vdash p$ makes its instance of monotonicity undecided, and its weakenings are not checked against it.

The same block then tests `keep` directly. One test fixes six cases of precedence, and two properties check associativity and the rank of the result on 300 generated findings with integer payloads each.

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

# q, p ⊢ p and p ⊢ p hold, and so does their cut q, p ⊢ p.
define passing_cut() : Bool !{} =
    let inner = D.Cons("q", D.Cons("p", D.Nil))
    let instances = D.Cons((inner, "p", D.Cons("p", D.Nil), "p"), D.Nil)
    let found <- MembershipLaws.transitivity(instances)
    clean[D.List[String] * String](found)

test "the membership logic is transitive on a cut of two judgments that hold" =
    expect passing_cut()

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

Monotonicity fails for a logic whose verdict ignores all premises but the last. In the block below, $p \vdash p$ holds and its weakening $p, q \vdash p$ is refuted, and the test expects the checker to return that weakening.

Transitivity fails for a logic that accepts at most two premises. In the logic `AtMostTwo` of the next block, the verdict is `Unknown` when there are no premises, `Yes` when the conclusion is among at most two premises, and `No` otherwise. Both $p, q \vdash p$ and $p, r \vdash r$ hold, and cutting the first into the second gives $p, q, r \vdash r$, which has three premises and is refuted. The first test expects `transitivity` to return that cut. The second test checks that a pair with a refuted premise is no instance of the law: with $p, q, s \vdash p$ as the judgment that is cut in, or with $p, r, s \vdash r$ as the judgment that receives the cut, the checker returns `Holds`.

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

Transitivity fails for a logic that accepts at most two premises. In the logic `AtMostTwo` of the block below, the verdict is `Unknown` when there are no premises, `Yes` when the conclusion is among at most two premises, and `No` otherwise. Both $p, q \vdash p$ and $p, r \vdash r$ hold, and cutting the first into the second gives $p, q, r \vdash r$, which has three premises and is refuted. The first test expects `transitivity` to return that cut. The second test checks that a pair with a refuted premise is no instance of the law: with $p, q, s \vdash p$ as the judgment that is cut in, or with $p, r, s \vdash r$ as the judgment that receives the cut, the checker returns `Holds`.

```qvr
module AtMostTwo
    module Lists = J.ListContexts(NameEquality)
    export family Formula : Type = Name
    export family Context : Type = D.List[String]
    export family Verdict : Type = Answer
    export define same_formula(a : String, b : String) : Bool !{} =
        return a == b
    export define entails(premises : D.List[String], conclusion : String) : Answer !{} =
        let n <- D.length[String](premises)
        let found <- D.member[String](D.eq_string, conclusion, premises)
        if n == 0 then
            return Unknown
        else
            if found && n <= 2 then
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

module AtMostTwoLaws = Laws(AtMostTwo, AtMostTwo)

define three() : D.List[String] !{} =
    return D.Cons("p", D.Cons("q", D.Cons("s", D.Nil)))

# p, q ⊢ p and p, r ⊢ r hold, and their cut p, q, r ⊢ r is refuted.
define three_premise_cut() : Bool !{} =
    let inner = D.Cons("p", D.Cons("q", D.Nil))
    let outer = D.Cons("p", D.Cons("r", D.Nil))
    let found <- AtMostTwoLaws.transitivity(D.Cons((inner, "p", outer, "r"), D.Nil))
    case found
        Fails((D.Cons("p", D.Cons("q", D.Cons("r", D.Nil))), "r")) =>
            return true
        _ =>
            return false

# p, q, s ⊢ p is refuted, so the pair is no instance of the law.
define refuted_inner() : Bool !{} =
    let inner <- three()
    let outer = D.Cons("p", D.Cons("r", D.Nil))
    let found <- AtMostTwoLaws.transitivity(D.Cons((inner, "p", outer, "r"), D.Nil))
    clean[D.List[String] * String](found)

# p, r, s ⊢ r is refuted, so the pair is no instance of the law.
define refuted_outer() : Bool !{} =
    let inner = D.Cons("p", D.Cons("q", D.Nil))
    let outer = D.Cons("p", D.Cons("r", D.Cons("s", D.Nil)))
    let found <- AtMostTwoLaws.transitivity(D.Cons((inner, "p", outer, "r"), D.Nil))
    clean[D.List[String] * String](found)

test "a logic of at most two premises is not transitive" =
    expect three_premise_cut()

test "a refuted premise makes a pair no instance of transitivity" =
    expect refuted_inner()
    expect refuted_outer()
```

The last block applies `VerdictLaws.exclusive` to the three answers of these logics. It passes them under the reading that `Membership` gives, and it returns `Unknown` under a reading in which `Unknown` both holds and is refuted.

The block ends with the four laws of the membership logic as properties, each checked at every assignment over the names $p$, $q$ and $r$: reflexivity on pairs of names, and the absence of a counterexample to monotonicity on every context and added name, to transitivity on every pair of contexts and names, and to the exclusivity of verdicts on every answer. The laws are stated here, at the application of `Laws` and `VerdictLaws` to `Membership`, because a property in the body of a functor is not run.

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

define reflexive_at(a : String, b : String) : Bool !{} =
    let found <- MembershipLaws.reflexivity(D.Cons(a, D.Cons(b, D.Nil)))
    clean[String](found)

define exclusive_at(v : Answer) : Bool !{} =
    let found <- MembershipVerdicts.exclusive(D.Cons(v, D.Nil))
    clean[Answer](found)

property "the membership logic is reflexive" forall (a : String in ["p", "q", "r"], b : String in ["p", "q", "r"]) =
    expect reflexive_at(a, b)

define monotone_at(p : Bool, q : Bool, r : Bool, a : String, b : String) : Bool !{} =
    let g <- context(p, q, r)
    let found <- MembershipLaws.monotonicity(D.Cons((g, a), D.Nil), D.Cons(b, D.Nil))
    let bad <- failed[D.List[String] * String](found)
    return not bad

define transitive_at(outer : D.List[String], a : String, inner : D.List[String], b : String) : Bool !{} =
    let found <- MembershipLaws.transitivity(D.Cons((outer, a, inner, b), D.Nil))
    let bad <- failed[D.List[String] * String](found)
    return not bad

property "the membership logic has no counterexample to monotonicity" forall (p : Bool, q : Bool, r : Bool, a : String in ["p", "q", "r"], b : String in ["p", "q", "r"]) =
    expect monotone_at(p, q, r, a, b)

property "the membership logic has no counterexample to transitivity" [limit=1000] forall (p : Bool, q : Bool, r : Bool, p2 : Bool, q2 : Bool, r2 : Bool, a : String in ["p", "q", "r"], b : String in ["p", "q", "r"]) =
    expect transitive_at(context(p, q, r), a, context(p2, q2, r2), b)

property "no answer of the membership logic both holds and is refuted" forall (v : Answer) =
    expect exclusive_at(v)
```
