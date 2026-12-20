---
title: Classical propositional logic
description: Evaluate formulas, decide finite truth-table entailment, and check natural-deduction proofs.
---

A valuation gives each propositional letter a truth value. It satisfies an entailment when either a premise is false or the conclusion is true. To decide entailment, `search` enumerates valuations of the letters that occur in the judgment, stopping as soon as one makes every premise true and the conclusion false. The search can certify validity after it has examined every valuation, and its budget counts complete valuations.

```qvr
import classical_logic.connectives as TruthValues
import logic.judgments as J
import logic.models as M
import std.data as D

export syntax Propositional
    sorts
        Formula : object
        Proof : object
        Name : data
    constructors
        Top : -> Formula
        Bottom : -> Formula
        Atom : Name -> Formula
        Neg : Formula -> Formula
        Conj : Formula, Formula -> Formula
        Disj : Formula, Formula -> Formula
        Imp : Formula, Formula -> Formula
        Trivial : -> Proof
        ExFalso : Formula, Proof -> Proof
        AndIntro : Proof, Proof -> Proof
        AndLeft : Proof -> Proof
        AndRight : Proof -> Proof
        OrLeft : Proof, Formula -> Proof
        OrRight : Formula, Proof -> Proof
        OrElim : Proof, (p : Proof).Proof, (q : Proof).Proof -> Proof
        ImpIntro : (a : Formula), (h : Proof : a).Proof -> Proof
        ImpElim : Proof, Proof -> Proof
        NegIntro : (a : Formula), (h : Proof : a).Proof -> Proof
        NegElim : Proof, Proof -> Proof
        Classical : Formula, (h : Proof).Proof -> Proof

export family Valuation : Type = D.List[String * Bool]
export family SearchVerdict : Type
    constructor Valid : SearchVerdict
    constructor Countervaluation : Valuation -> SearchVerdict
    constructor Incomplete : SearchVerdict

export family Verdict : Type = SearchVerdict

export family Problem : Type
    constructor InvalidBudget : Problem

export define evaluate(v : Valuation, formula : Propositional.Formula) : Bool !{} =
    case formula motive => Bool
        Top =>
            TruthValues.truth()
        Bottom =>
            TruthValues.falsity()
        Atom(name) =>
            let entry <- D.lookup[String, Bool](D.eq_string, name, v)
            case entry
                D.Some(truth) =>
                    return truth
                D.None =>
                    return false
        Neg(a) =>
            let x <- evaluate(v, a)
            TruthValues.negate(x)
        Conj(a, b) =>
            let x <- evaluate(v, a)
            let y <- evaluate(v, b)
            TruthValues.both(x, y)
        Disj(a, b) =>
            let x <- evaluate(v, a)
            let y <- evaluate(v, b)
            TruthValues.either(x, y)
        Imp(a, b) =>
            let x <- evaluate(v, a)
            let y <- evaluate(v, b)
            TruthValues.implies(x, y)

export define is_countervaluation(v : Valuation, premises : D.List[Propositional.Formula], conclusion : Propositional.Formula) : Bool !{} =
    let assumptions <- D.all[Propositional.Formula](value, premises)
    let result <- evaluate(v, conclusion)
    return assumptions && not result
where
    define value(a : Propositional.Formula) : Bool !{} =
        evaluate(v, a)

define collect_letters(seen : D.List[String], formula : Propositional.Formula) : D.List[String] !{} =
    case formula motive => D.List[String]
        Top =>
            return seen
        Bottom =>
            return seen
        Atom(name) =>
            let present <- D.member[String](D.eq_string, name, seen)
            if present then
                return seen
            else
                return D.Cons(name, seen)
        Neg(a) =>
            collect_letters(seen, a)
        Conj(a, b) =>
            collect_both(seen, a, b)
        Disj(a, b) =>
            collect_both(seen, a, b)
        Imp(a, b) =>
            collect_both(seen, a, b)
where
    define collect_both(start : D.List[String], a : Propositional.Formula, b : Propositional.Formula) : D.List[String] !{} =
        let after_left <- collect_letters(start, a)
        collect_letters(after_left, b)

family SearchState : Type = {verdict : Verdict, remaining : Int}

define visit(letters : D.List[String], v : Valuation, premises : D.List[Propositional.Formula], conclusion : Propositional.Formula, budget : Int) : SearchState !{} =
    if budget == 0 then
        return {verdict = Incomplete, remaining = 0}
    else
        case letters
            D.Nil =>
                let disproves <- is_countervaluation(v, premises, conclusion)
                if disproves then
                    return {verdict = Countervaluation(v), remaining = budget - 1}
                else
                    return {verdict = Valid, remaining = budget - 1}
            D.Cons(name, rest) =>
                let first <- visit(rest, D.Cons((name, false), v), premises, conclusion, budget)
                case first.verdict
                    Valid =>
                        visit(rest, D.Cons((name, true), v), premises, conclusion, first.remaining)
                    _ =>
                        return first

export define search(premises : D.List[Propositional.Formula], conclusion : Propositional.Formula, budget : Int) : D.Result[Problem, Verdict] !{} =
    if budget < 0 then
        return D.Err(InvalidBudget)
    else
        let letters <- D.fold_left[Propositional.Formula, D.List[String]](collect_letters, D.Nil, D.Cons(conclusion, premises))
        let result <- visit(letters, D.Nil, premises, conclusion, budget)
        return D.Ok(result.verdict)

export module Classification : J.ClassifiedVerdicts
    export family Verdict : Type = SearchVerdict

    export define classify(v : Verdict) : J.VerdictStatus !{} =
        case v motive => J.VerdictStatus
            Valid =>
                return J.Entailed
            Countervaluation(_) =>
                return J.Refuted
            Incomplete =>
                return J.Undetermined

export module Verdicts = J.VerdictReaders(Classification)

export module BooleanModels : M.Satisfaction
    export family Formula : Type = Propositional.Formula
    export family Context : Type = D.List[Formula]
    export family Model : Type = Valuation
    export family Value : Type = Bool

    export define same_formula(a : Formula, b : Formula) : Bool !{} =
        Propositional.Formula.eq(a, b)

    export define value(v : Model, a : Formula) : Bool !{} =
        evaluate(v, a)

    export define satisfies(v : Model, premises : Context, conclusion : Formula) : M.Status !{} =
        let counter <- is_countervaluation(v, premises, conclusion)
        if counter then
            return M.Unsatisfied
        else
            return M.Satisfied
```

The lookup in `evaluate` uses the first assignment for each letter and gives unlisted letters the value false. `search` assigns every letter in the premises and conclusion exactly once per valuation. `BooleanModels` implements `logic.models.Satisfaction`, so the same judgment can also be evaluated over a class of valuations chosen by a caller.

## Natural deduction

A proof term gives either an assumption from the context or the rule used to construct it. The typing judgment `Derives` reads the formula that a proof establishes. For instance, `ImpIntro` checks its body with one additional assumption, while `Classical` checks a derivation of falsity with the negation of its stated conclusion among the assumptions.

```qvr
export judgment Derives(ctx : Context[Formula] in, proof : Proof in, a : Formula out)
    rule assumption : lookup(ctx, i, A) |- Derives(ctx, Proof.var(i), A)
    rule truth : |- Derives(ctx, Trivial, Top)
    rule explosion : Derives(ctx, P, Bottom) |- Derives(ctx, ExFalso(A, P), A)
    rule and_intro : Derives(ctx, P, A), Derives(ctx, Q, B) |- Derives(ctx, AndIntro(P, Q), Conj(A, B))
    rule and_left : Derives(ctx, P, Conj(A, B)) |- Derives(ctx, AndLeft(P), A)
    rule and_right : Derives(ctx, P, Conj(A, B)) |- Derives(ctx, AndRight(P), B)
    rule or_left : Derives(ctx, P, A) |- Derives(ctx, OrLeft(P, B), Disj(A, B))
    rule or_right : Derives(ctx, Q, B) |- Derives(ctx, OrRight(A, Q), Disj(A, B))
    rule or_elim : Derives(ctx, S, Disj(A, B)), Derives((ctx, p : A), P[p], C), Derives((ctx, q : B), Q[q], C) |- Derives(ctx, OrElim(S, p. P[p], q. Q[q]), C)
    rule imp_intro : Derives((ctx, h : A), P[h], B) |- Derives(ctx, ImpIntro(A, h. P[h]), Imp(A, B))
    rule imp_elim : Derives(ctx, P, Imp(A, B)), Derives(ctx, Q, A) |- Derives(ctx, ImpElim(P, Q), B)
    rule neg_intro : Derives((ctx, h : A), P[h], Bottom) |- Derives(ctx, NegIntro(A, h. P[h]), Neg(A))
    rule neg_elim : Derives(ctx, P, Neg(A)), Derives(ctx, Q, A) |- Derives(ctx, NegElim(P, Q), Bottom)
    rule reductio : Derives((ctx, h : Neg(A)), P[h], Bottom) |- Derives(ctx, Classical(A, h. P[h]), A)
```

## Tests

```qvr
define modus_ponens() : Bool !{} =
    let p : Propositional.Formula = Atom("p")
    let q : Propositional.Formula = Atom("q")
    let result <- search(D.Cons(p, D.Cons(Imp(p, q), D.Nil)), q, 4)
    case result
        D.Ok(Valid) =>
            return true
        _ =>
            return false

define invalid_converse() : Bool !{} =
    let p : Propositional.Formula = Atom("p")
    let q : Propositional.Formula = Atom("q")
    let premises : D.List[Propositional.Formula] = D.Cons(q, D.Cons(Imp(p, q), D.Nil))
    let result <- search(premises, p, 4)
    case result
        D.Ok(Countervaluation(v)) =>
            is_countervaluation(v, premises, p)
        _ =>
            return false

define exhausted() : Bool !{} =
    let p : Propositional.Formula = Atom("p")
    let result <- search(D.Nil, Disj(p, Neg(p)), 1)
    case result
        D.Ok(verdict) =>
            let holds <- Verdicts.holds(verdict)
            let refuted <- Verdicts.refuted(verdict)
            let classified <- Classification.classify(verdict)
            return (classified == J.Undetermined) && not holds && not refuted
        D.Err(_) =>
            return false

test "modus ponens exhausts the four valuations" =
    expect modus_ponens()

test "a countervaluation refutes the converse" =
    expect invalid_converse()

test "one valuation leaves excluded middle undecided" =
    expect exhausted()
```
