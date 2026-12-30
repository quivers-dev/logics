---
title: "Proof search in the sequent calculi"
description: "Backward proof search for the calculi of substructural_logic.sequents, stated as a deduction whose certificates are read as the certificates of the checker."
---

A client with a calculus and a sequent needs a certificate that proves the sequent, or the information that none exists. This module states proof search for the calculi of [`substructural_logic.sequents.calculus`](calculus.qvr.md) as a deduction over their rule instances. Like those calculi, it is generic in the language of formulas. [`substructural_logic.sequent_logics`](../sequent_logics.qvr.md) applies it to the Lambek formulas, and the tests of the search are in that module.

## Search

Search proceeds backward from the goal. To prove a sequent $S$, it asks which rule instances have $S$ as their conclusion, and an instance with two premises poses two further questions, both of which must be answered before the question about $S$ is.

The deduction `Search` below records a question as `ask(C, S, N)`, where $C$ is the calculus and $N$ is the number of contractions on the path from the initial question, and it records an answer as `done(C, S, N)`. The rule `generate` computes the instances that `steps` lists for $S$, the rules `offer` and `rest` make each of them available as an `option`, and the rules `descend`, `branch_left`, and `branch_right` ask about its premises. A question that is asked a second time is the same item of the chart, and so it is answered once.

Contraction is bounded by a budget, which applies to each branch of a proof separately. The rule `copy` carries the pragma `#[uses = copies]`, so each use of it spends one unit of the budget, and it raises the count $N$ on the question it poses. The count keeps a question that is asked afresh apart from the same question reached by a contraction: with a budget of one, a proof of the first may contract and a proof of the second may not. A test in [`substructural_logic.sequent_logics`](../sequent_logics.qvr.md) depends on the difference. In $a \circ a \vdash (a \bullet a) \bullet (a \bullet (a \bullet a))$ the question $a \vdash a \bullet a$ is asked in the left premise and again in the right premise after one contraction, and without the count the answer to the first would serve as the answer to the second. At a budget of one the search thus finds no proof and is incomplete. The rule `unary` requires an answer at the count of the question that was posed, and both premises of `binary` are asked at the count of the conclusion, so a proof may contract once on each of its two branches.

No rule other than contraction increases the total number of connectives, forks, and brackets of a sequent from conclusion to premise, and every formula in a premise is a subformula of one in the conclusion. Without contraction, the set of sequents reachable from the goal is thus finite, and so is the set of questions. This argument is given here on paper, and the package does not check it mechanically.

The interpretation `read` keeps only the inferences of a proof. An answer by the identity or by the unit axiom is the leaf `Close`. An answer by `unary` or by `binary` is an `Apply` or a `Split` that records the step with the certificates of its premises, and the value that `read` computes for the premise that names the step is discarded.

`search(calc, s, contractions)` returns one of four results. `Proved` returns the certificate that `read` gives, and `Refuted` reports that search exhausted the alternatives. `Incomplete` reports that search found no proof and was stopped by the contraction budget or by a limit on the chart, and `Invalid` reports that the goal is not well formed or the budget is negative. Search does not pass the certificate it returns to `check`, and a caller that wants the independent check runs it. `search` allows 10,000 items and 1,000,000 units of work, and `prove(calc, s)` is `search` with a budget of zero. `bounded_search(calc, s, contractions, items, work)` takes the two limits as arguments and returns `Invalid` unless both are positive. It calls `Search.Certificate.search` with the facts, the answer it looks for, the two limits, the budget, and the order `SearchOrder.Earliest`.

```qvr
import std.semiring
import std.data as D
import substructural_logic as SL
import substructural_logic.sequents.calculus as S

object SearchSpace : FinSet 1

#! Proof search in the sequent calculi over a language of formulas.
export module SequentSearch(F : SL.Formulas)
    module Calc = S.Sequents(F)

    define contraction(inference : Calc.Inference) : Int !{} =
        case inference
            Calc.Structural(Calc.Contract(_), _, _) =>
                return 1
            _ =>
                return 0

    deduction Search[W = std.semiring.Boolean] : SearchSpace -> SearchSpace [start=done]
        constructor ask : Calc.Calculus, Calc.Sequent, Int -> Item
        constructor choices : Calc.Calculus, Calc.Sequent, Int, D.List[Calc.Step] -> Item
        constructor option : Calc.Calculus, Calc.Sequent, Int, Calc.Step -> Item
        constructor child : Calc.Calculus, Calc.Sequent, Int, Calc.Inference, Calc.Sequent, Int -> Item
        constructor done : Calc.Calculus, Calc.Sequent, Int -> Item
        rule generate : ask(C, S, N) |- choices(C, S, N, Calc.steps(C, S))
        rule offer : choices(C, S, N, D.Cons(T, R)) |- option(C, S, N, T)
        rule rest : choices(C, S, N, D.Cons(T, R)) |- choices(C, S, N, R)
        rule axiom_id : option(C, S, N, Calc.Identity) |- done(C, S, N)
        rule axiom_unit : option(C, S, N, Calc.UnitR) |- done(C, S, N)
        rule simple : option(C, S, N, Calc.Premise(I, X)) |- child(C, S, N, I, X, N) when contraction(I) == 0
        rule copy : option(C, S, N, Calc.Premise(I, X)) |- child(C, S, N, I, X, N + 1) when contraction(I) == 1 #[uses = copies]
        rule descend : child(C, S, N, I, X, K) |- ask(C, X, K)
        rule branch_left : option(C, S, N, Calc.Premises(I, X, Y)) |- ask(C, X, N)
        rule branch_right : option(C, S, N, Calc.Premises(I, X, Y)) |- ask(C, Y, N)
        rule unary : child(C, S, N, I, X, K), done(C, X, K) |- done(C, S, N)
        rule binary : option(C, S, N, Calc.Premises(I, X, Y)), done(C, X, N), done(C, Y, N) |- done(C, S, N)

    interpret read : Search -> Calc.Proof
        rule generate = discard
        rule offer = discard
        rule rest = discard
        rule axiom_id = discard
        rule axiom_unit = discard
        rule simple = discard
        rule copy = discard
        rule descend = discard
        rule branch_left = discard
        rule branch_right = discard
        rule unary = one_child
        rule binary = two_children
        axiom fact = seed

    define discard(previous : Calc.Proof) : Calc.Proof !{} =
        return Calc.Close

    define seed(item : Search.Item) : Calc.Proof !{} =
        return Calc.Close

    define one_child(c : Calc.Calculus, s : Calc.Sequent, n : Int, i : Calc.Inference, x : Calc.Sequent, k : Int, request : Calc.Proof, p : Calc.Proof) : Calc.Proof !{} =
        return Calc.Apply(Calc.Premise(i, x), p)

    define two_children(c : Calc.Calculus, s : Calc.Sequent, n : Int, i : Calc.Inference, x : Calc.Sequent, y : Calc.Sequent, request : Calc.Proof, p : Calc.Proof, q : Calc.Proof) : Calc.Proof !{} =
        return Calc.Split(Calc.Premises(i, x, y), p, q)

    export define bounded_search(calc : Calc.Calculus, s : Calc.Sequent, contractions : Int, items : Int, work : Int) : Calc.Result !{} =
        let start <- Calc.canonical(calc, s)
        case start
            D.Some(goal) if contractions >= 0 && items > 0 && work > 0 =>
                let root = Search.ask(calc, goal, 0)
                let facts = Search.weighted_cons(root, true, Search.weighted_nil)
                let target = Search.done(calc, goal, 0)
                let found <- Search.Certificate.search(facts, target, items, work, contractions, Search.SearchOrder.Earliest)
                case found
                    Search.WitnessResult.Proved(cert) =>
                        let proof <- read(cert)
                        return Calc.Proved(proof)
                    Search.WitnessResult.Refuted =>
                        return Calc.Refuted
                    Search.WitnessResult.Incomplete(_) =>
                        return Calc.Incomplete
                    _ =>
                        return Calc.Invalid
            _ =>
                return Calc.Invalid

    export define search(calc : Calc.Calculus, s : Calc.Sequent, contractions : Int) : Calc.Result !{} =
        bounded_search(calc, s, contractions, 10000, 1000000)

    export define prove(calc : Calc.Calculus, s : Calc.Sequent) : Calc.Result !{} =
        let found <- search(calc, s, 0)
        return found
```
