---
title: Classical propositional logic
description: Evaluate formulas, decide finite truth-table entailment, and check natural-deduction proofs.
---

A client of propositional logic needs to know whether a conclusion follows classically from a list of premises and, if it does not, which assignment of truth values shows that it does not. A valuation assigns a truth value to each propositional letter, and a countervaluation for the judgment $\Gamma \vDash A$ is a valuation under which every formula in $\Gamma$ is true and $A$ is false. The judgment holds exactly when it has no countervaluation. This module settles the judgment in two ways: (i) a truth-table search that enumerates valuations within a budget; and (ii) a deduction that reads the conclusion off a natural-deduction proof.

## Truth-table search

The block below defines the syntax `Propositional`, whose `Formula` sort has the constants `Top` and `Bottom`, the letters `Atom(name)` and the connectives `Neg`, `Conj`, `Disj` and `Imp`, and whose `Proof` sort is used in the second half of the module. It then defines valuations, evaluation, the search and two adapters to the interfaces of `logic`. Every exported definition has the empty effect row `!{}`.

A `Valuation` is a list of pairs of a letter and a truth value. `evaluate(v, formula)` computes the truth value of a formula with the operations of [`classical_logic.connectives`](connectives.qvr.md). It reads the first pair listed for a letter and returns `Some` of the value. A letter that the valuation does not list has no value, and the result for a formula with such a letter is `None`. `is_countervaluation(v, premises, conclusion)` is true exactly when every premise evaluates to true under `v` and the conclusion evaluates to false, so a formula without a value counts as neither.

`search(premises, conclusion, budget)` collects the $n$ letters that occur in the premises and the conclusion and enumerates their $2^n$ valuations, trying false before true for each letter and stopping at the first countervaluation. The budget counts complete valuations. A negative budget gives `Err(InvalidBudget)`. Otherwise the result is `Ok` of one of three verdicts: `Countervaluation(v)`, where `v` assigns each of the $n$ letters exactly once; `Valid`, which is returned only after all $2^n$ valuations have been examined; and `Incomplete`, which is returned when the budget is spent before either outcome. A budget of $2^n$ thus always decides the judgment, and a budget of zero never does, since a judgment without letters still has one valuation to examine.

`Classification` maps the three verdicts to the statuses `Entailed`, `Refuted` and `Undetermined` of `logic.judgments`, and `Verdicts` gives the corresponding readers `holds` and `refuted`. `BooleanModels` implements `logic.models.Satisfaction` with valuations as models: `satisfies` returns `NoValue` when the valuation leaves a premise or the conclusion without a value. Otherwise it returns `Unsatisfied` exactly when the valuation is a countervaluation, and `Satisfied` if it is not.

```qvr
import classical_logic.connectives as TruthValues
import logic.judgments as J
import logic.models as M
import std.data as D
import std.semiring

object Domain : FinSet 1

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
        Assumed : Formula -> Proof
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
deriving (Fold) for Propositional.Proof

export family Valuation : Type = D.List[String * Bool]
export family SearchVerdict : Type
    constructor Valid : SearchVerdict
    constructor Countervaluation : Valuation -> SearchVerdict
    constructor Incomplete : SearchVerdict

export family Verdict : Type = SearchVerdict

export family Problem : Type
    constructor InvalidBudget : Problem

# The truth value of a formula under a valuation, from the first pair listed for each letter.
# A letter that the valuation does not list has no value, and neither has a formula with such a
# letter.
export define evaluate(v : Valuation, formula : Propositional.Formula) : D.Option[Bool] !{} =
    Propositional.Formula.fold[D.Option[Bool]](top, bottom, letter, negate, both, either, implies, formula)
where
    define top() : D.Option[Bool] !{} =
        let truth <- TruthValues.truth()
        return D.Some(truth)
    define bottom() : D.Option[Bool] !{} =
        let falsity <- TruthValues.falsity()
        return D.Some(falsity)
    define letter(name : String) : D.Option[Bool] !{} =
        D.lookup[String, Bool](D.eq_string, name, v)
    define negate(x : D.Option[Bool]) : D.Option[Bool] !{} =
        case x
            D.Some(a) =>
                let result <- TruthValues.negate(a)
                return D.Some(result)
            D.None =>
                return D.None
    define both(x : D.Option[Bool], y : D.Option[Bool]) : D.Option[Bool] !{} =
        lift(TruthValues.both, x, y)
    define either(x : D.Option[Bool], y : D.Option[Bool]) : D.Option[Bool] !{} =
        lift(TruthValues.either, x, y)
    define implies(x : D.Option[Bool], y : D.Option[Bool]) : D.Option[Bool] !{} =
        lift(TruthValues.implies, x, y)

# A binary connective on truth values, applied when both arguments have a value.
define lift(operation : Bool * Bool -> Bool !{}, x : D.Option[Bool], y : D.Option[Bool]) : D.Option[Bool] !{} =
    case (x, y)
        (D.Some(a), D.Some(b)) =>
            let result <- operation(a, b)
            return D.Some(result)
        (D.None, _) =>
            return D.None
        (D.Some(_), D.None) =>
            return D.None

# Whether a formula is true under a valuation; a formula without a value is not.
define true_under(v : Valuation, a : Propositional.Formula) : Bool !{} =
    let found <- evaluate(v, a)
    case found
        D.Some(truth) =>
            return truth
        D.None =>
            return false

# Whether a formula is false under a valuation; a formula without a value is not.
define false_under(v : Valuation, a : Propositional.Formula) : Bool !{} =
    let found <- evaluate(v, a)
    case found
        D.Some(truth) =>
            return not truth
        D.None =>
            return false

export define is_countervaluation(v : Valuation, premises : D.List[Propositional.Formula], conclusion : Propositional.Formula) : Bool !{} =
    let assumptions <- D.all[Propositional.Formula](premise, premises)
    let refuted <- false_under(v, conclusion)
    return assumptions && refuted
where
    define premise(a : Propositional.Formula) : Bool !{} =
        true_under(v, a)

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
    export family Value : Type = D.Option[Bool]

    export define same_formula(a : Formula, b : Formula) : Bool !{} =
        Propositional.Formula.eq(a, b)

    export define value(v : Model, a : Formula) : D.Option[Bool] !{} =
        evaluate(v, a)

    export define satisfies(v : Model, premises : Context, conclusion : Formula) : M.Status !{} =
        let assigned <- D.all[Formula](valued, D.Cons(conclusion, premises))
        let counter <- is_countervaluation(v, premises, conclusion)
        if assigned then
            if counter then
                return M.Unsatisfied
            else
                return M.Satisfied
        else
            return M.NoValue
    where
        define valued(a : Formula) : Bool !{} =
            let found <- evaluate(v, a)
            case found
                D.Some(_) =>
                    return true
                D.None =>
                    return false
```

Since `BooleanModels` implements the shared satisfaction signature, a caller can also pass it to `logic.models.Consequence` and evaluate a judgment over a class of valuations of its own choosing. A verdict of that kind concerns the listed valuations only, and it coincides with the verdict of `search` when the class contains every valuation of the letters in the judgment. A valuation in the class must list those letters, since the judgment otherwise has no value under it.

## Natural deduction

The proof terms of `Propositional` are the derivations of a natural-deduction calculus in the sense of [Gentzen (1935, Section II)](https://doi.org/10.1007/BF01201353). A term is either `Assumed(A)`, an assumption of $A$, a variable bound by the constructor that discharges it, or a constructor that records the last rule applied. The calculus has the introduction and elimination rules for the connectives, with `ExFalso` as the elimination rule for `Bottom`, and the classical rule `Classical`, which is indirect proof: to derive $A$, derive `Bottom` from the assumption `Neg(A)`. Gentzen's classical calculus NK instead adds the law of excluded middle to the intuitionistic rules.

The deduction `Derives` defined below infers the conclusion of a proof: from the item `infer(P)` it derives `has(P, A)` exactly when `P` proves $A$ from the assumptions `Assumed(...)` that it leaves open. A constructor carries a formula wherever the conclusion could not otherwise be read off its subproofs. `OrLeft(P, B)` and `OrRight(A, Q)` carry the disjunct that is not proved, `ExFalso(A, P)` and `Classical(A, h. P)` carry their conclusions, and `ImpIntro(A, h. P)` and `NegIntro(A, h. P)` carry the assumption that they discharge. A rule with a binder opens the scope at the assumption it discharges. For instance, `imp_intro` derives `has(ImpIntro(A, h. P[h]), Imp(A, B))` when the body `P[Assumed(A)]` has `B`, and the two branches of `or_elim` must have the same formula `C` under their respective disjuncts. Each rule whose premises name subproofs has an `_open` rule that asks for their conclusions. `conclusions(p)` reads the formulas that the closure of `infer(p)` gives `p`, which are one formula or none. `assumptions(p)` lists the assumptions that `p` leaves open, and `derives(premises, p, a)` is true when each of them is among the premises and `a` is among the conclusions of `p`.

No rule applies to a proof whose subproofs have conclusions of the wrong form, or to a variable that no constructor of the proof binds, and the proof then has no conclusion. The package does not prove that the calculus is sound or complete for the truth-table semantics above. The tests at the end of the module exercise the deduction in three ways: (i) they infer the conclusion of one closed proof for each of the fourteen rules; (ii) they confirm that one misapplication of each rule has no conclusion, where each misapplication is one that a version of the rule with a dropped or weakened premise would accept; and (iii) they confirm that `search` finds each of the fourteen conclusions, and excluded middle, valid by truth table. The comparison of the calculus with the truth tables thus covers these closed conclusions only, which is evidence of soundness on the samples and not a proof of soundness or completeness.

```qvr
#! Natural deduction for classical propositional logic, inferring the
#! conclusion of a proof: `infer(P)` asks for the conclusion of `P`, and
#! `has(P, A)` says that `P` proves `A` from the assumptions it leaves open.
export deduction Derives[W = std.semiring.Boolean] : Domain -> Domain
    atoms done
    constructor infer : Propositional.Proof -> Item
    constructor has : Propositional.Proof * Propositional.Formula -> Item
    rule assumption : infer(Assumed(A)) |- has(Assumed(A), A)
    rule truth : infer(Trivial) |- has(Trivial, Top)
    rule explosion_open : infer(ExFalso(A, P)) |- infer(P)
    rule explosion : infer(ExFalso(A, P)), has(P, Bottom) |- has(ExFalso(A, P), A)
    rule and_open_left : infer(AndIntro(P, Q)) |- infer(P)
    rule and_open_right : infer(AndIntro(P, Q)) |- infer(Q)
    rule and_intro : infer(AndIntro(P, Q)), has(P, A), has(Q, B) |- has(AndIntro(P, Q), Conj(A, B))
    rule and_left_open : infer(AndLeft(P)) |- infer(P)
    rule and_left : infer(AndLeft(P)), has(P, Conj(A, B)) |- has(AndLeft(P), A)
    rule and_right_open : infer(AndRight(P)) |- infer(P)
    rule and_right : infer(AndRight(P)), has(P, Conj(A, B)) |- has(AndRight(P), B)
    rule or_left_open : infer(OrLeft(P, B)) |- infer(P)
    rule or_left : infer(OrLeft(P, B)), has(P, A) |- has(OrLeft(P, B), Disj(A, B))
    rule or_right_open : infer(OrRight(A, Q)) |- infer(Q)
    rule or_right : infer(OrRight(A, Q)), has(Q, B) |- has(OrRight(A, Q), Disj(A, B))
    rule or_elim_open : infer(OrElim(S, p. P[p], q. Q[q])) |- infer(S)
    rule or_elim_open_left : infer(OrElim(S, p. P[p], q. Q[q])), has(S, Disj(A, B)) |- infer(P[Assumed(A)])
    rule or_elim_open_right : infer(OrElim(S, p. P[p], q. Q[q])), has(S, Disj(A, B)) |- infer(Q[Assumed(B)])
    rule or_elim : infer(OrElim(S, p. P[p], q. Q[q])), has(S, Disj(A, B)), has(P[Assumed(A)], C), has(Q[Assumed(B)], C) |- has(OrElim(S, p. P[p], q. Q[q]), C)
    rule imp_open : infer(ImpIntro(A, h. P[h])) |- infer(P[Assumed(A)])
    rule imp_intro : infer(ImpIntro(A, h. P[h])), has(P[Assumed(A)], B) |- has(ImpIntro(A, h. P[h]), Imp(A, B))
    rule imp_elim_open_major : infer(ImpElim(P, Q)) |- infer(P)
    rule imp_elim_open_minor : infer(ImpElim(P, Q)) |- infer(Q)
    rule imp_elim : infer(ImpElim(P, Q)), has(P, Imp(A, B)), has(Q, A) |- has(ImpElim(P, Q), B)
    rule neg_open : infer(NegIntro(A, h. P[h])) |- infer(P[Assumed(A)])
    rule neg_intro : infer(NegIntro(A, h. P[h])), has(P[Assumed(A)], Bottom) |- has(NegIntro(A, h. P[h]), Neg(A))
    rule neg_elim_open_major : infer(NegElim(P, Q)) |- infer(P)
    rule neg_elim_open_minor : infer(NegElim(P, Q)) |- infer(Q)
    rule neg_elim : infer(NegElim(P, Q)), has(P, Neg(A)), has(Q, A) |- has(NegElim(P, Q), Bottom)
    rule reductio_open : infer(Classical(A, h. P[h])) |- infer(P[Assumed(Neg(A))])
    rule reductio : infer(Classical(A, h. P[h])), has(P[Assumed(Neg(A))], Bottom) |- has(Classical(A, h. P[h]), A)

#! The conclusions the closure of `infer(p)` gives `p`: one formula or none.
export define conclusions(p : Propositional.Proof) : D.List[Propositional.Formula] !{} =
    let rows <- Derives.closure(Derives.weighted_cons(Derives.infer(p), true, Derives.weighted_nil))
    collect(rows)
where
    define collect(rows : Derives.WeightedItems) : D.List[Propositional.Formula] !{} =
        Derives.WeightedItems.fold[D.List[Propositional.Formula]](u -> D.Nil, cell, rows)
    define cell(row : Derives.Item * Bool * D.List[Propositional.Formula]) : D.List[Propositional.Formula] !{} =
        case row
            (Derives.has(q, a), true, rest) =>
                let mine <- Propositional.Proof.eq(q, p)
                if mine then
                    return D.Cons(a, rest)
                else
                    return rest
            (_, _, rest) =>
                return rest

# A proof as the assumptions it leaves open, added to those collected.
family Open : Type = D.List[Propositional.Formula] -> D.List[Propositional.Formula] !{}

#! The assumptions `Assumed(A)` that `p` leaves open, from the right.
export define assumptions(p : Propositional.Proof) : D.List[Propositional.Formula] !{} =
    let collect <- Propositional.Proof.fold[Open](assumed, none, formula_then, then, same, same, then_formula, formula_then, cases, formula_then, then, formula_then, then, formula_then, variable, p)
    collect(D.Nil)
where
    define keep(xs : D.List[Propositional.Formula]) : D.List[Propositional.Formula] !{} =
        return xs
    define assumed(a : Propositional.Formula) : Open !{} =
        return add
    where
        define add(xs : D.List[Propositional.Formula]) : D.List[Propositional.Formula] !{} =
            return D.Cons(a, xs)
    define none() : Open !{} =
        return keep
    define same(x : Open) : Open !{} =
        return x
    define then(x : Open, y : Open) : Open !{} =
        return both
    where
        define both(xs : D.List[Propositional.Formula]) : D.List[Propositional.Formula] !{} =
            let right <- y(xs)
            x(right)
    define formula_then(a : Propositional.Formula, x : Open) : Open !{} =
        return x
    define then_formula(x : Open, a : Propositional.Formula) : Open !{} =
        return x
    define cases(s : Open, x : Open, y : Open) : Open !{} =
        let right <- then(x, y)
        then(s, right)
    define variable(i : Int) : Open !{} =
        return keep

#! Whether `p` proves `a` and leaves open only assumptions among `premises`.
export define derives(premises : D.List[Propositional.Formula], p : Propositional.Proof, a : Propositional.Formula) : Bool !{} =
    let open <- assumptions(p)
    let covered <- D.all[Propositional.Formula](listed, open)
    if covered then
        let found <- conclusions(p)
        D.member[Propositional.Formula](Propositional.Formula.eq, a, found)
    else
        return false
where
    define listed(assumption : Propositional.Formula) : Bool !{} =
        D.member[Propositional.Formula](Propositional.Formula.eq, assumption, premises)
```

## Tests

The first test below checks the treatment of unlisted letters. Under the empty valuation, $p \lor \neg p$ has no value and $\bot \to \top$ is true, and `satisfies` returns `NoValue` for $\vDash p$ under the empty valuation and `Unsatisfied` under the valuation that makes $p$ false.

The next three tests each run `search` on one judgment. First, $p, p \to q \vDash q$ has two letters, and a budget of four suffices to return `Valid`. Second, $q, p \to q \vDash p$ is refuted, and the test passes the returned valuation back to `is_countervaluation`. Third, $\vDash p \lor \neg p$ with a budget of one is left `Incomplete`, since one of its two valuations is unexamined, and the test checks that the verdict is classified as `Undetermined` and that neither reader accepts it.

The other six tests check `Derives` in the three ways that the section on natural deduction lists, and in three more. The fourteen accepted proofs and the fourteen misapplications are those of the rules in the order of the deduction, and the conclusions are those that each rule's usual reading assigns. The truth-table test also checks that a letter on its own is not valid and that a budget of one leaves excluded middle `Incomplete`, so a search that returned `Valid` regardless would fail it. The remaining tests infer excluded middle from a classical proof, reject an implication whose body names an assumption that no binder makes, and check that `derives` needs a premise for each assumption that a proof leaves open.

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

# A letter that the valuation does not list has no value, while a constant has one under every
# valuation; a judgment with an unlisted letter is not satisfied or unsatisfied, and the same
# judgment under a valuation of its letters is.
define unlisted_letter() : Bool * Bool * Bool * Bool !{} =
    let p : Propositional.Formula = Atom("p")
    let open_letter <- evaluate(D.Nil, Disj(p, Neg(p)))
    let constant <- evaluate(D.Nil, Imp(Bottom, Top))
    let unvalued <- BooleanModels.satisfies(D.Nil, D.Nil, p)
    let valued <- BooleanModels.satisfies(D.Cons(("p", false), D.Nil), D.Nil, p)
    let first <- no_value(open_letter)
    let second <- has_value(constant, true)
    return (first, second, unvalued == M.NoValue, valued == M.Unsatisfied)
where
    define no_value(x : D.Option[Bool]) : Bool !{} =
        case x
            D.None =>
                return true
            D.Some(_) =>
                return false
    define has_value(x : D.Option[Bool], expected : Bool) : Bool !{} =
        case x
            D.Some(truth) =>
                return truth == expected
            D.None =>
                return false

test "a letter the valuation does not list has no value" =
    expect unlisted_letter() == (true, true, true, true)

test "modus ponens exhausts the four valuations" =
    expect modus_ponens()

test "a countervaluation refutes the converse" =
    expect invalid_converse()

test "one valuation leaves excluded middle undecided" =
    expect exhausted()

define h(i : Int) : Propositional.Proof !{} =
    return Propositional.Proof.var(i)

define lam(a : Propositional.Formula, body : Propositional.Proof) : Propositional.Proof !{} =
    return ImpIntro(a, body)

define inferred(p : Propositional.Proof, a : Propositional.Formula) : Bool !{} =
    let found <- conclusions(p)
    D.List.eq[Propositional.Formula](Propositional.Formula.eq, found, D.Cons(a, D.Nil))

define rejected(p : Propositional.Proof) : Bool !{} =
    let found <- conclusions(p)
    D.List.eq[Propositional.Formula](Propositional.Formula.eq, found, D.Nil)

# One closed proof per rule, each with the conclusion that the rule's usual
# reading assigns to it. Inside a binder the newest assumption is variable 0.
define accepted() : D.List[Propositional.Proof * Propositional.Formula] !{} =
    let p = Atom("p")
    let q = Atom("q")
    let h0 <- h(0)
    let h1 <- h(1)
    let xs0 = (ImpIntro(p, ImpIntro(q, h1)), Imp(p, Imp(q, p)))
    let xs1 = (Trivial, Top)
    let xs2 = (ImpIntro(Bottom, ExFalso(p, h0)), Imp(Bottom, p))
    let xs3 = (ImpIntro(p, ImpIntro(q, AndIntro(h1, h0))), Imp(p, Imp(q, Conj(p, q))))
    let xs4 = (ImpIntro(Conj(p, q), AndLeft(h0)), Imp(Conj(p, q), p))
    let xs5 = (ImpIntro(Conj(p, q), AndRight(h0)), Imp(Conj(p, q), q))
    let xs6 = (ImpIntro(p, OrLeft(h0, q)), Imp(p, Disj(p, q)))
    let xs7 = (ImpIntro(q, OrRight(p, h0)), Imp(q, Disj(p, q)))
    let xs8 = (ImpIntro(Disj(p, q), OrElim(h0, OrRight(q, h0), OrLeft(h0, p))), Imp(Disj(p, q), Disj(q, p)))
    let xs9 = (ImpIntro(p, ImpIntro(q, h0)), Imp(p, Imp(q, q)))
    let xs10 = (ImpIntro(Imp(p, q), ImpIntro(p, ImpElim(h1, h0))), Imp(Imp(p, q), Imp(p, q)))
    let xs11 = (ImpIntro(p, NegIntro(Neg(p), NegElim(h0, h1))), Imp(p, Neg(Neg(p))))
    let xs12 = (ImpIntro(Neg(p), ImpIntro(p, NegElim(h1, h0))), Imp(Neg(p), Imp(p, Bottom)))
    let xs13 = (ImpIntro(Neg(Neg(p)), Classical(p, NegElim(h1, h0))), Imp(Neg(Neg(p)), p))
    return D.Cons(xs0, D.Cons(xs1, D.Cons(xs2, D.Cons(xs3, D.Cons(xs4, D.Cons(xs5, D.Cons(xs6, D.Cons(xs7, D.Cons(xs8, D.Cons(xs9, D.Cons(xs10, D.Cons(xs11, D.Cons(xs12, D.Cons(xs13, D.Nil))))))))))))))

# One closed proof per rule that no rule derives. Each fails at a step of the
# rule in the same position of `accepted`, so a version of that rule with a
# dropped or weakened premise would accept it.
define misapplied() : D.List[Propositional.Proof] !{} =
    let p = Atom("p")
    let q = Atom("q")
    let r = Atom("r")
    let h0 <- h(0)
    let h1 <- h(1)
    let h2 <- h(2)
    let xs0 = ImpIntro(p, ImpIntro(q, h2))
    let xs1 = ExFalso(p, Trivial)
    let xs2 = ImpIntro(q, ExFalso(p, h0))
    let xs3 = ImpIntro(p, AndIntro(h0, AndLeft(h0)))
    let xs4 = ImpIntro(Disj(p, q), AndLeft(h0))
    let xs5 = ImpIntro(Imp(p, q), AndRight(h0))
    let xs6 = ImpIntro(p, OrLeft(AndLeft(h0), q))
    let xs7 = ImpIntro(q, OrRight(p, AndRight(h0)))
    let xs8 = ImpIntro(Disj(p, q), OrElim(h0, h0, h0))
    let xs9 = ImpIntro(p, h1)
    let xs10 = ImpIntro(Imp(p, q), ImpIntro(r, ImpElim(h1, h0)))
    let xs11 = ImpIntro(p, NegIntro(q, h1))
    let xs12 = ImpIntro(Neg(p), ImpIntro(q, NegElim(h1, h0)))
    let xs13 = Classical(p, h0)
    return D.Cons(xs0, D.Cons(xs1, D.Cons(xs2, D.Cons(xs3, D.Cons(xs4, D.Cons(xs5, D.Cons(xs6, D.Cons(xs7, D.Cons(xs8, D.Cons(xs9, D.Cons(xs10, D.Cons(xs11, D.Cons(xs12, D.Cons(xs13, D.Nil))))))))))))))

define each_inferred() : Bool !{} =
    let rows <- accepted()
    D.all[Propositional.Proof * Propositional.Formula](row, rows)
where
    define row(x : Propositional.Proof * Propositional.Formula) : Bool !{} =
        let (p, a) = x
        inferred(p, a)

define each_rejected() : Bool !{} =
    let proofs <- misapplied()
    D.all[Propositional.Proof](rejected, proofs)

# 2 to the number of letters of `a`: a budget that covers every valuation.
define covering(a : Propositional.Formula) : Int !{} =
    let letters <- collect_letters(D.Nil, a)
    D.fold_left[String, Int](double, 1, letters)
where
    define double(n : Int, name : String) : Int !{} =
        return 2 * n

define valid(a : Propositional.Formula) : Bool !{} =
    let budget <- covering(a)
    let result <- search(D.Nil, a, budget)
    case result
        D.Ok(Valid) =>
            return true
        _ =>
            return false

define truth_tables() : Bool !{} =
    let p = Atom("p")
    let rows <- accepted()
    let conclusions_valid <- D.all[Propositional.Proof * Propositional.Formula](row, rows)
    let middle <- valid(Disj(p, Neg(p)))
    let letter <- valid(p)
    let short <- search(D.Nil, Disj(p, Neg(p)), 1)
    case short
        D.Ok(Incomplete) =>
            return conclusions_valid && middle && not letter
        _ =>
            return false
where
    define row(x : Propositional.Proof * Propositional.Formula) : Bool !{} =
        let (_, a) = x
        valid(a)

define excluded_middle() : Bool !{} =
    let p = Atom("p")
    let not_p = Neg(p)
    let middle = Disj(p, not_p)
    let h0 <- h(0)
    let h1 <- h(1)
    let inner = NegElim(h1, OrLeft(h0, not_p))
    let proof = Classical(middle, NegElim(h0, OrRight(p, NegIntro(p, inner))))
    inferred(proof, middle)

define open_assumptions() : Bool !{} =
    let p = Atom("p")
    let q = Atom("q")
    let proof = ImpElim(Assumed(Imp(p, q)), Assumed(p))
    let h0 <- h(0)
    let premises = D.Cons(p, D.Cons(Imp(p, q), D.Nil))
    let both <- derives(premises, proof, q)
    let one <- derives(D.Cons(p, D.Nil), proof, q)
    let wrong <- derives(premises, proof, p)
    let open <- assumptions(proof)
    let discharged <- assumptions(ImpIntro(p, ImpElim(Assumed(Imp(p, q)), h0)))
    let in_order <- D.List.eq[Propositional.Formula](Propositional.Formula.eq, open, D.Cons(Imp(p, q), D.Cons(p, D.Nil)))
    let one_left <- D.List.eq[Propositional.Formula](Propositional.Formula.eq, discharged, D.Cons(Imp(p, q), D.Nil))
    return both && not one && not wrong && in_order && one_left

test "each rule infers the conclusion of a closed proof that ends in it" =
    expect each_inferred()

test "a misapplication of each rule has no conclusion" =
    expect each_rejected()

test "each inferred conclusion, and excluded middle, is valid by truth table" =
    expect truth_tables()

test "classical reductio proves excluded middle" =
    expect excluded_middle()

test "an implication does not bind an assumption outside it" =
    expect rejected(ImpIntro(Atom("p"), Propositional.Proof.var(1)))

test "a proof derives its conclusion from the premises that cover its open assumptions" =
    expect open_assumptions()
```

## References

- Gentzen, G. (1935). Untersuchungen über das logische Schließen. I. *Mathematische Zeitschrift*, 39(1), 176–210. [doi:10.1007/BF01201353](https://doi.org/10.1007/BF01201353)
