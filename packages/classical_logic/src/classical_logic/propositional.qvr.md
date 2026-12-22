---
title: Classical propositional logic
description: Evaluate formulas, decide finite truth-table entailment, and check natural-deduction proofs.
---

A client of propositional logic needs to know whether a conclusion follows classically from a list of premises and, if it does not, which assignment of truth values shows that it does not. A valuation assigns a truth value to each propositional letter, and a countervaluation for the judgment $\Gamma \vDash A$ is a valuation under which every formula in $\Gamma$ is true and $A$ is false. The judgment holds exactly when it has no countervaluation. This module settles the judgment in two ways: (i) a truth-table search that enumerates valuations within a budget; and (ii) a judgment that reads the conclusion off a natural-deduction proof.

## Truth-table search

The fence below defines the syntax `Propositional`, whose `Formula` sort has the constants `Top` and `Bottom`, the letters `Atom(name)` and the connectives `Neg`, `Conj`, `Disj` and `Imp`, and whose `Proof` sort is used in the second half of the module. It then defines valuations, evaluation, the search and two adapters to the interfaces of `logic`. Every exported definition has the empty effect row `!{}`.

A `Valuation` is a list of pairs of a letter and a truth value. `evaluate(v, formula)` computes the truth value of a formula with the operations of [`classical_logic.connectives`](connectives.qvr.md). It reads the first pair listed for a letter and takes an unlisted letter to be false, so a partial list is evaluated as its completion by falsity. `is_countervaluation(v, premises, conclusion)` is true exactly when every premise evaluates to true under `v` and the conclusion evaluates to false.

`search(premises, conclusion, budget)` collects the $n$ letters that occur in the premises and the conclusion and enumerates their $2^n$ valuations, trying false before true for each letter and stopping at the first countervaluation. The budget counts complete valuations. A negative budget gives `Err(InvalidBudget)`. Otherwise the result is `Ok` of one of three verdicts: `Countervaluation(v)`, where `v` assigns each of the $n$ letters exactly once; `Valid`, which is returned only after all $2^n$ valuations have been examined; and `Incomplete`, which is returned when the budget is spent before either outcome. A budget of $2^n$ thus always decides the judgment, and a budget of zero never does, since a judgment without letters still has one valuation to examine.

`Classification` maps the three verdicts to the statuses `Entailed`, `Refuted` and `Undetermined` of `logic.judgments`, and `Verdicts` gives the corresponding readers `holds` and `refuted`. `BooleanModels` implements `logic.models.Satisfaction` with valuations as models: `satisfies` returns `Unsatisfied` exactly when the valuation is a countervaluation and `Satisfied` otherwise, and it never returns `NoValue`.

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

deriving (Fold) for Propositional.Formula

export family Valuation : Type = D.List[String * Bool]
export family SearchVerdict : Type
    constructor Valid : SearchVerdict
    constructor Countervaluation : Valuation -> SearchVerdict
    constructor Incomplete : SearchVerdict

export family Verdict : Type = SearchVerdict

export family Problem : Type
    constructor InvalidBudget : Problem

export define evaluate(v : Valuation, formula : Propositional.Formula) : Bool !{} =
    Propositional.Formula.fold[Bool](top, bottom, letter, TruthValues.negate, TruthValues.both, TruthValues.either, TruthValues.implies, formula)
where
    define top() : Bool !{} =
        TruthValues.truth()
    define bottom() : Bool !{} =
        TruthValues.falsity()
    define letter(name : String) : Bool !{} =
        let entry <- D.lookup[String, Bool](D.eq_string, name, v)
        case entry
            D.Some(truth) =>
                return truth
            D.None =>
                return false

export define is_countervaluation(v : Valuation, premises : D.List[Propositional.Formula], conclusion : Propositional.Formula) : Bool !{} =
    let assumptions <- D.all[Propositional.Formula](value, premises)
    let result <- evaluate(v, conclusion)
    return assumptions && not result
where
    define value(a : Propositional.Formula) : Bool !{} =
        evaluate(v, a)

# A formula as the step that adds its letters, left to right, to those seen.
family Letters : Type = D.List[String] -> D.List[String] !{}

define collect_letters(seen : D.List[String], formula : Propositional.Formula) : D.List[String] !{} =
    let collect <- Propositional.Formula.fold[Letters](constant, constant, letter, same, both, both, both, formula)
    collect(seen)
where
    define keep(names : D.List[String]) : D.List[String] !{} =
        return names
    define constant() : Letters !{} =
        return keep
    define letter(name : String) : Letters !{} =
        return add
    where
        define add(names : D.List[String]) : D.List[String] !{} =
            let present <- D.member[String](D.eq_string, name, names)
            if present then
                return names
            else
                return D.Cons(name, names)
    define same(x : Letters) : Letters !{} =
        return x
    define both(x : Letters, y : Letters) : Letters !{} =
        return add
    where
        define add(names : D.List[String]) : D.List[String] !{} =
            let left <- x(names)
            y(left)

family SearchState : Type = {verdict : Verdict, remaining : Int}

# The letters still to assign, as the search from a partial valuation and a
# remaining budget.
family Visit : Type = Valuation * Int -> SearchState !{}

define visit(letters : D.List[String], v : Valuation, premises : D.List[Propositional.Formula], conclusion : Propositional.Formula, budget : Int) : SearchState !{} =
    let search_from <- D.List.fold[String, Visit](complete, branch, letters)
    search_from(v, budget)
where
    define complete() : Visit !{} =
        return at
    where
        define at(u : Valuation, left : Int) : SearchState !{} =
            if left == 0 then
                return {verdict = Incomplete, remaining = 0}
            else
                let disproves <- is_countervaluation(u, premises, conclusion)
                if disproves then
                    return {verdict = Countervaluation(u), remaining = left - 1}
                else
                    return {verdict = Valid, remaining = left - 1}
    define branch(name : String, rest : Visit) : Visit !{} =
        return at
    where
        define at(u : Valuation, left : Int) : SearchState !{} =
            if left == 0 then
                return {verdict = Incomplete, remaining = 0}
            else
                let first <- rest(D.Cons((name, false), u), left)
                case first.verdict
                    Valid =>
                        rest(D.Cons((name, true), u), first.remaining)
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

Since `BooleanModels` implements the shared satisfaction signature, a caller can also pass it to `logic.models.Consequence` and evaluate a judgment over a class of valuations of its own choosing. A verdict of that kind concerns the listed valuations only, and it coincides with the verdict of `search` when the class contains every valuation of the letters in the judgment.

## Natural deduction

The proof terms of `Propositional` are the derivations of a natural-deduction calculus in the sense of [Gentzen (1935)](https://doi.org/10.1007/BF01201353). A term is either a variable, which stands for an assumption in the context, or a constructor that records the last rule applied. The calculus has the introduction and elimination rules for the connectives, with `ExFalso` as the elimination rule for `Bottom`, and the classical rule `Classical`, which is indirect proof: to derive $A$, derive `Bottom` from the assumption `Neg(A)`. Gentzen's classical calculus NK instead adds the law of excluded middle to the intuitionistic rules.

The judgment `Derives(ctx, proof, a)` defined below takes the context and the proof as inputs and returns the formula as an output, so it infers the conclusion of a proof. A constructor carries a formula wherever the conclusion could not otherwise be read off its subproofs. `OrLeft(P, B)` and `OrRight(A, Q)` carry the disjunct that is not proved, `ExFalso(A, P)` and `Classical(A, h. P)` carry their conclusions, and `ImpIntro(A, h. P)` and `NegIntro(A, h. P)` carry the assumption that they discharge. A rule with a binder checks its body in the context extended by the bound assumption. For instance, `imp_intro` derives `B` from `P[h]` under `h : A`, and the two branches of `or_elim` must derive the same formula `C` under their respective disjuncts.

No rule applies to a proof whose subproofs have conclusions of the wrong form, or to a variable with no assumption in the context, and the judgment then fails. The package does not prove that the calculus is sound or complete for the truth-table semantics above. The host check `checks/test_proofs.py` exercises the judgment in three ways: (i) it infers the conclusion of one closed proof for each of the fourteen rules; (ii) it confirms that one misapplication of each rule is rejected, where each misapplication is one that a version of the rule with a dropped or weakened premise would accept; and (iii) it confirms that `search` finds each of the fourteen conclusions, and excluded middle, valid by truth table. The comparison of the calculus with the truth tables thus covers these closed conclusions only, which is evidence of soundness on the samples and not a proof of soundness or completeness.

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

The three tests below each run `search` on one judgment. First, $p, p \to q \vDash q$ has two letters, and a budget of four suffices to return `Valid`. Second, $q, p \to q \vDash p$ is refuted, and the test passes the returned valuation back to `is_countervaluation`. Third, $\vDash p \lor \neg p$ with a budget of one is left `Incomplete`, since one of its two valuations is unexamined, and the test checks that the verdict is classified as `Undetermined` and that neither reader accepts it.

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

## References

- Gentzen, G. (1935). Untersuchungen über das logische Schließen. I. *Mathematische Zeitschrift*, 39(1), 176–210. [doi:10.1007/BF01201353](https://doi.org/10.1007/BF01201353)
