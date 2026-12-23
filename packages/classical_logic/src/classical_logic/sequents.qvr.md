---
title: Classical sequents
description: Proofs and refutations of classical propositional sequents in the calculus G3c, with certificates.
---

A client that needs a proof of a classical entailment, and not only the absence of a countervaluation, needs a calculus whose proof search terminates. This module states the sequent calculus G3c of [Troelstra and Schwichtenberg (2000, Section 3.5)](https://doi.org/10.1017/CBO9781139168717) for the formulas of [`classical_logic.propositional`](propositional.qvr.md) as a deduction. It gives negation and `Top` primitive rules, where the book defines them from implication and `Bottom`. In G3c every rule is invertible and every premise has fewer connectives than its conclusion, so the search for a proof of a sequent terminates with a proof or with a refutation, and no budget of valuations is needed to decide a sequent ([Troelstra and Schwichtenberg, 2000](https://doi.org/10.1017/CBO9781139168717)).

## Sequents as items

A sequent $\Gamma \Rightarrow \Delta$ has a finite multiset of formulas on each side. The item `need(G, D)` asks for a proof of the sequent with antecedent `G` and succedent `D`, and `done(G, D)` records one. A side is built from the formulas `f(A)` and the end marker `rest` by the binary constructor `and`, and the theory `Multisets` makes `and` associative and commutative. The deduction reads the theory through the view `multisets`, so a rule written for the formula at the head of a side applies to every formula of it, and the order in which a client lists the formulas of a side does not matter.

Each side always contains `rest`, so an empty side is `rest` alone and no unit law is needed. The axioms close a sequent with one atom on both sides, with `Bottom` in the antecedent, or with `Top` in the succedent. Each connective has a left and a right rule, and each rule has an `_open` rule for each premise, which asks for that premise when the conclusion is needed, and a closing rule, which records the conclusion when its premises are proved. The left rule for implication, for instance, needs $\Gamma \Rightarrow \Delta, A$ and $B, \Gamma \Rightarrow \Delta$ for $A \to B, \Gamma \Rightarrow \Delta$.

`sequent(premises, conclusions)` builds the pair of sides of a sequent, and `prove(premises, conclusion)` runs `G3c.Certificate.search` on the sequent with one conclusion and returns its result. The result is `Proved` with a certificate, which `G3c.Certificate.check` replays, or `Refuted` when the closure of the need items contains no proof. `provable(premises, conclusion)` is `Some(true)` for `Proved`, `Some(false)` for `Refuted`, and `None` when the search does not decide it, as when it stops at its limits. Since every premise of a rule is smaller than its conclusion, the closure is finite. `prove` still passes the search two limits, at which it reports the sequent as undecided, and the sequents of the tests are decided within them.

`Classical` presents G3c as a logic for the signatures of the `logic` package. A context is a list of premises, a verdict is the result of `prove`, a proof is a certificate, and the models are the valuations of `classical_logic.propositional`. A verdict holds when it is `Proved` and is refuted when it is `Refuted`. `witness` returns the certificate of a verdict that holds, and `check` replays a certificate against the sequent of its judgment and accepts it when the replay is valid. `value` and `satisfies` are those of `BooleanModels` in `classical_logic.propositional`, and `single`, `weakenings`, and `cuts` are the list-context operations of `ListContexts`.

```qvr
import classical_logic.propositional as C
import logic as L
import std.data as D
import std.semiring
open C (Propositional, Top, Bottom, Atom, Neg, Conj, Disj, Imp)

object Domain : FinSet 1

#! The combination of formulas on one side of a sequent.
export theory Combination
    sorts Side
    operations
        and : Side, Side -> Side

#! Combination up to the order of its parts and their grouping.
export theory Multisets
    include Combination
    equations
        associate : and(and(x, y), z) = and(x, and(y, z))
        exchange : and(x, y) = and(y, x)

#! The rules of G3c, with a side as a combination of formulas and `rest`.
export deduction signature Rules
    atoms rest
    constructor f : Propositional.Formula -> Item
    constructor and : Item * Item -> Item
    constructor need : Item * Item -> Item
    constructor done : Item * Item -> Item
    rule axiom : need(and(f(C.Atom(P)), G), and(f(C.Atom(P)), D)) |- done(and(f(C.Atom(P)), G), and(f(C.Atom(P)), D))
    rule bottom_left : need(and(f(C.Bottom), G), D) |- done(and(f(C.Bottom), G), D)
    rule top_right : need(G, and(f(C.Top), D)) |- done(G, and(f(C.Top), D))
    rule neg_left_open : need(and(f(C.Neg(A)), G), D) |- need(G, and(f(A), D))
    rule neg_left : need(and(f(C.Neg(A)), G), D), done(G, and(f(A), D)) |- done(and(f(C.Neg(A)), G), D)
    rule neg_right_open : need(G, and(f(C.Neg(A)), D)) |- need(and(f(A), G), D)
    rule neg_right : need(G, and(f(C.Neg(A)), D)), done(and(f(A), G), D) |- done(G, and(f(C.Neg(A)), D))
    rule conj_left_open : need(and(f(C.Conj(A, B)), G), D) |- need(and(f(A), and(f(B), G)), D)
    rule conj_left : need(and(f(C.Conj(A, B)), G), D), done(and(f(A), and(f(B), G)), D) |- done(and(f(C.Conj(A, B)), G), D)
    rule conj_right_open_left : need(G, and(f(C.Conj(A, B)), D)) |- need(G, and(f(A), D))
    rule conj_right_open_right : need(G, and(f(C.Conj(A, B)), D)) |- need(G, and(f(B), D))
    rule conj_right : need(G, and(f(C.Conj(A, B)), D)), done(G, and(f(A), D)), done(G, and(f(B), D)) |- done(G, and(f(C.Conj(A, B)), D))
    rule disj_left_open_left : need(and(f(C.Disj(A, B)), G), D) |- need(and(f(A), G), D)
    rule disj_left_open_right : need(and(f(C.Disj(A, B)), G), D) |- need(and(f(B), G), D)
    rule disj_left : need(and(f(C.Disj(A, B)), G), D), done(and(f(A), G), D), done(and(f(B), G), D) |- done(and(f(C.Disj(A, B)), G), D)
    rule disj_right_open : need(G, and(f(C.Disj(A, B)), D)) |- need(G, and(f(A), and(f(B), D)))
    rule disj_right : need(G, and(f(C.Disj(A, B)), D)), done(G, and(f(A), and(f(B), D))) |- done(G, and(f(C.Disj(A, B)), D))
    rule imp_left_open_left : need(and(f(C.Imp(A, B)), G), D) |- need(G, and(f(A), D))
    rule imp_left_open_right : need(and(f(C.Imp(A, B)), G), D) |- need(and(f(B), G), D)
    rule imp_left : need(and(f(C.Imp(A, B)), G), D), done(G, and(f(A), D)), done(and(f(B), G), D) |- done(and(f(C.Imp(A, B)), G), D)
    rule imp_right_open : need(G, and(f(C.Imp(A, B)), D)) |- need(and(f(A), G), and(f(B), D))
    rule imp_right : need(G, and(f(C.Imp(A, B)), D)), done(and(f(A), G), and(f(B), D)) |- done(G, and(f(C.Imp(A, B)), D))

#! A side read as a multiset.
export view multisets : Multisets -> Rules
    Side => Item
    and(x, y) => and(x, y)

#! The calculus G3c for classical propositional logic.
export deduction G3c[W = std.semiring.Boolean] : Domain -> Domain
    extends Rules, multisets

#! The side with the given formulas and `rest`.
export define side(formulas : D.List[Propositional.Formula]) : G3c.Item !{} =
    D.List.fold[Propositional.Formula, G3c.Item](empty, add, formulas)
where
    define empty() : G3c.Item !{} =
        return G3c.rest
    define add(a : Propositional.Formula, tail : G3c.Item) : G3c.Item !{} =
        return G3c.and(G3c.f(a), tail)

#! The antecedent and the succedent of a sequent.
export define sequent(premises : D.List[Propositional.Formula], conclusions : D.List[Propositional.Formula]) : G3c.Item * G3c.Item !{} =
    let g <- side(premises)
    let d <- side(conclusions)
    return (g, d)

#! The search for a proof of the sequent from `premises` to `conclusion`.
export define prove(premises : D.List[Propositional.Formula], conclusion : Propositional.Formula) : G3c.WitnessResult !{} =
    let (g, d) <- sequent(premises, D.Cons(conclusion, D.Nil))
    let facts = G3c.weighted_cons(G3c.need(g, d), true, G3c.weighted_nil)
    G3c.Certificate.search(facts, G3c.done(g, d), 100000, 10000000)

#! Whether G3c proves the sequent from `premises` to `conclusion`, or `None` when the search does not decide it.
export define provable(premises : D.List[Propositional.Formula], conclusion : Propositional.Formula) : D.Option[Bool] !{} =
    let r <- prove(premises, conclusion)
    case r
        G3c.WitnessResult.Proved(_) =>
            return D.Some(true)
        G3c.WitnessResult.Refuted =>
            return D.Some(false)
        G3c.WitnessResult.Incomplete(_) =>
            return D.None
        G3c.WitnessResult.Invalid_query(_) =>
            return D.None
        G3c.WitnessResult.Valid =>
            return D.None
        G3c.WitnessResult.Invalid_certificate(_, _) =>
            return D.None

module FormulaEquality : L.Equality
    export family Formula : Type = Propositional.Formula
    export define same_formula(a : Propositional.Formula, b : Propositional.Formula) : Bool !{} =
        Propositional.Formula.eq(a, b)

#! G3c as a logic: a context is a list of premises, a verdict is the result of the search, a proof
#! is a certificate, and the models are the valuations of `classical_logic.propositional`.
export module Classical
    module Lists = L.ListContexts(FormulaEquality)
    export family Formula : Type = Propositional.Formula
    export family Context : Type = D.List[Propositional.Formula]
    export family Verdict : Type = G3c.WitnessResult
    export family Proof : Type = G3c.Certificate
    export family Model : Type = C.Valuation
    export family Value : Type = D.Option[Bool]

    export define same_formula(a : Propositional.Formula, b : Propositional.Formula) : Bool !{} =
        Propositional.Formula.eq(a, b)

    export define entails(premises : D.List[Propositional.Formula], conclusion : Propositional.Formula) : G3c.WitnessResult !{} =
        prove(premises, conclusion)

    export define holds(v : G3c.WitnessResult) : Bool !{} =
        case v
            G3c.WitnessResult.Proved(_) =>
                return true
            _ =>
                return false

    export define refuted(v : G3c.WitnessResult) : Bool !{} =
        case v
            G3c.WitnessResult.Refuted =>
                return true
            _ =>
                return false

    export define witness(v : G3c.WitnessResult) : D.Option[G3c.Certificate] !{} =
        case v
            G3c.WitnessResult.Proved(c) =>
                return D.Some(c)
            _ =>
                return D.None

    export define check(premises : D.List[Propositional.Formula], proof : G3c.Certificate, conclusion : Propositional.Formula) : Bool !{} =
        let (g, d) <- sequent(premises, D.Cons(conclusion, D.Nil))
        let facts = G3c.weighted_cons(G3c.need(g, d), true, G3c.weighted_nil)
        let replayed <- G3c.Certificate.check(facts, G3c.done(g, d), proof)
        case replayed
            G3c.WitnessResult.Valid =>
                return true
            _ =>
                return false

    export define single(a : Propositional.Formula) : D.List[Propositional.Formula] !{} =
        Lists.single(a)

    export define weakenings(g : D.List[Propositional.Formula], a : Propositional.Formula) : D.List[D.List[Propositional.Formula]] !{} =
        Lists.weakenings(g, a)

    export define cuts(outer : D.List[Propositional.Formula], a : Propositional.Formula, inner : D.List[Propositional.Formula]) : D.List[D.List[Propositional.Formula]] !{} =
        Lists.cuts(outer, a, inner)

    export define value(v : C.Valuation, a : Propositional.Formula) : D.Option[Bool] !{} =
        C.BooleanModels.value(v, a)

    export define satisfies(v : C.Valuation, premises : D.List[Propositional.Formula], conclusion : Propositional.Formula) : L.Status !{} =
        C.BooleanModels.satisfies(v, premises, conclusion)
```

## Tests

The tests compare G3c with the truth tables of `classical_logic.propositional`. The property states that, for every generated formula, G3c proves it exactly when `search` finds it valid with a budget of 4096 valuations, and that neither search is left unfinished. A generated formula is at most four constructors deep and so has at most eight atoms, whose truth table the budget covers.

The next test checks five tautologies, among them Peirce's law $((p \to q) \to p) \to p$, which has no intuitionistic proof, and four non-theorems. The third test checks two sequents with premises and one whose premise does not suffice, and it checks that a certificate the search returns passes `G3c.Certificate.check` for its own sequent and fails for another. The fourth test checks that the order in which the formulas of a side are listed does not change the verdict.

The last test runs the law checkers of `logic` on `Classical`. On four sample formulas, one judgment and one cut, it expects no counterexample to reflexivity, monotonicity, or transitivity. On five judgments, of which three are provable, it expects the search to agree with the certificate checker and to be sound and complete for the four valuations of $p$ and $q$, and it expects no verdict both to hold and to be refuted.

```qvr
define decided(a : Propositional.Formula) : Bool !{} =
    let r <- prove(D.Nil, a)
    let verdict <- C.search(D.Nil, a, 4096)
    case (r, verdict)
        (G3c.WitnessResult.Proved(_), D.Ok(C.Valid)) =>
            return true
        (G3c.WitnessResult.Refuted, D.Ok(C.Countervaluation(_))) =>
            return true
        _ =>
            return false

property "G3c proves a formula exactly when its truth table is valid" [cases=300, seed=1, size=4] forall (a : Propositional.Formula) =
    expect decided(a)

test "tautologies are proved and non-theorems refuted" =
    let p = Atom("p")
    let q = Atom("q")
    expect provable(D.Nil, Disj(p, Neg(p))) == D.Some(true)
    expect provable(D.Nil, Imp(Neg(Neg(p)), p)) == D.Some(true)
    expect provable(D.Nil, Imp(Imp(Imp(p, q), p), p)) == D.Some(true)
    expect provable(D.Nil, Imp(Conj(p, q), Conj(q, p))) == D.Some(true)
    expect provable(D.Nil, Imp(Bottom, q)) == D.Some(true)
    expect provable(D.Nil, Imp(p, q)) == D.Some(false)
    expect provable(D.Nil, Disj(p, q)) == D.Some(false)
    expect provable(D.Nil, Imp(Disj(p, q), p)) == D.Some(false)
    expect provable(D.Nil, Bottom) == D.Some(false)

define replayed() : Bool !{} =
    let p = Atom("p")
    let q = Atom("q")
    let premises = D.Cons(p, D.Cons(Imp(p, q), D.Nil))
    let r <- prove(premises, q)
    let (g, d) <- sequent(premises, D.Cons(q, D.Nil))
    let (h, e) <- sequent(premises, D.Cons(p, D.Cons(q, D.Nil)))
    let facts = G3c.weighted_cons(G3c.need(g, d), true, G3c.weighted_nil)
    case r
        G3c.WitnessResult.Proved(certificate) =>
            let own <- G3c.Certificate.check(facts, G3c.done(g, d), certificate)
            let other <- G3c.Certificate.check(facts, G3c.done(h, e), certificate)
            case (own, other)
                (G3c.WitnessResult.Valid, G3c.WitnessResult.Invalid_certificate(_, _)) =>
                    return true
                _ =>
                    return false
        _ =>
            return false

test "premises are used, and a certificate proves only its own sequent" =
    let p = Atom("p")
    let q = Atom("q")
    expect provable(D.Cons(p, D.Cons(Imp(p, q), D.Nil)), q) == D.Some(true)
    expect provable(D.Cons(Disj(p, q), D.Cons(Neg(p), D.Nil)), q) == D.Some(true)
    expect provable(D.Cons(Imp(p, q), D.Nil), q) == D.Some(false)
    expect replayed()

test "the order of the formulas on a side does not matter" =
    let p = Atom("p")
    let q = Atom("q")
    let r = Atom("r")
    expect provable(D.Cons(Conj(p, q), D.Cons(Neg(r), D.Nil)), Conj(q, p)) == D.Some(true)
    expect provable(D.Cons(Neg(r), D.Cons(Conj(p, q), D.Nil)), Conj(q, p)) == D.Some(true)
    expect provable(D.Cons(Neg(r), D.Cons(Conj(p, q), D.Nil)), r) == D.Some(false)

module ClassicalLaws = L.Laws(Classical, Classical)
module ClassicalSearch = L.SearchLaws(Classical)
module ClassicalVerdicts = L.VerdictLaws(Classical)

define judgments() : D.List[D.List[Propositional.Formula] * Propositional.Formula] !{} =
    let p = Atom("p")
    let q = Atom("q")
    let empty = (D.Nil : D.List[Propositional.Formula])
    let modus = (D.Cons(Imp(p, q), D.Cons(p, D.Nil)), q)
    let middle = (empty, Disj(p, Neg(p)))
    let peirce = (empty, Imp(Imp(Imp(p, q), p), p))
    let converse = (D.Cons(Imp(p, q), D.Cons(q, D.Nil)), p)
    let missing = (D.Cons(p, D.Nil), q)
    return D.Cons(modus, D.Cons(middle, D.Cons(peirce, D.Cons(converse, D.Cons(missing, D.Nil)))))

define valuations() : D.List[C.Valuation] !{} =
    let both = D.Cons(("p", true), D.Cons(("q", true), D.Nil))
    let first = D.Cons(("p", true), D.Cons(("q", false), D.Nil))
    let second = D.Cons(("p", false), D.Cons(("q", true), D.Nil))
    let neither = D.Cons(("p", false), D.Cons(("q", false), D.Nil))
    return D.Cons(both, D.Cons(first, D.Cons(second, D.Cons(neither, D.Nil))))

# The laws of a logic on G3c: reflexivity, monotonicity and transitivity, agreement of search with
# the certificate checker, soundness and completeness over the four valuations of p and q, and
# exclusive verdicts.
define classical_laws() : Bool * Bool * Bool * Bool * Bool * Bool * Bool !{} =
    let p = Atom("p")
    let q = Atom("q")
    let samples = D.Cons(p, D.Cons(Neg(p), D.Cons(Imp(p, q), D.Cons(Disj(p, q), D.Nil))))
    let reflexive <- ClassicalLaws.reflexivity(samples)
    let r <- L.clean[Propositional.Formula](reflexive)
    let base = D.Cons((D.Cons(Imp(p, q), D.Cons(p, D.Nil)), q), D.Nil)
    let monotone <- ClassicalLaws.monotonicity(base, samples)
    let m <- L.clean[D.List[Propositional.Formula] * Propositional.Formula](monotone)
    let cut = D.Cons((D.Cons(p, D.Cons(Imp(p, q), D.Nil)), q, D.Cons(q, D.Cons(Neg(q), D.Nil)), Bottom), D.Nil)
    let transitive <- ClassicalLaws.transitivity(cut)
    let t <- L.clean[D.List[Propositional.Formula] * Propositional.Formula](transitive)
    let js <- judgments()
    let vs <- valuations()
    let agreed <- ClassicalSearch.agreement(js)
    let a <- L.clean[D.List[Propositional.Formula] * Propositional.Formula](agreed)
    let sound <- ClassicalSearch.soundness(js, vs)
    let s <- L.clean[D.List[Propositional.Formula] * Propositional.Formula](sound)
    let complete <- ClassicalSearch.completeness(js, vs)
    let c <- L.clean[D.List[Propositional.Formula] * Propositional.Formula](complete)
    let verdicts <- D.List.map[D.List[Propositional.Formula] * Propositional.Formula, G3c.WitnessResult](verdict, js)
    let exclusive <- ClassicalVerdicts.exclusive(verdicts)
    let e <- L.clean[G3c.WitnessResult](exclusive)
    return (r, m, t, a, s, c, e)
where
    define verdict(judgment : D.List[Propositional.Formula] * Propositional.Formula) : G3c.WitnessResult !{} =
        let (g, goal) = judgment
        Classical.entails(g, goal)

test "G3c satisfies the laws of a logic and is sound and complete for the valuations" =
    expect classical_laws() == (true, true, true, true, true, true, true)
```

## References

- Troelstra, A. S., & Schwichtenberg, H. (2000). *Basic Proof Theory* (2nd ed.). Cambridge University Press. [doi:10.1017/CBO9781139168717](https://doi.org/10.1017/CBO9781139168717)
