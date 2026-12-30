---
title: "Many-valued propositional logics"
description: "K3, LP, ST, TS, and Bochvar's logic, each built from a truth-value algebra and premise and conclusion standards by one functor."
---

The three-valued logics in common use validate different arguments, and a client that compares them needs to know which of their parts accounts for each difference. A many-valued logic gives a formula one of several truth values, and its consequence relation says which values the premises and the conclusion of a valid judgment must take. Logics of this kind differ in two independent ways: (i) in the algebra of truth values that interprets the connectives; and (ii) in the *standards* that a premise and a conclusion must meet.

The package provides five logics over three values, which the code names `True`, `False`, and `Undefined`. Strong Kleene logic K3, whose connectives are those of [Kleene (1938)](https://doi.org/10.2307/2267778), requires every premise and the conclusion to be true. The logic of paradox LP of [Priest (1979)](https://doi.org/10.1007/BF00258428) requires only that none of them take the value `False`. The middle value is often understood in LP as applying where truth and falsity overlap, and in K3 as applying in the gap between them (Cobreros et al., 2012, §2.2), and the code names it `Undefined` under either reading.

The mixed logics ST and TS of [Cobreros, Égré, Ripley, and van Rooij (2012)](https://doi.org/10.1007/s10992-010-9165-z) take the strict standard on one side of the turnstile and the tolerant one on the other. Cobreros et al. (2012, Definition 17) define the two relations over models with similarity relations, and the three-valued presentation used here follows the correspondence of their §2.2 (Theorem 3). The logic of [Bochvar (1981)](https://doi.org/10.1080/01445348108837023), which was first published in 1938 and is cited here in its English translation, keeps the standards of K3 and changes the algebra, so that a compound with an undefined part is itself undefined.

The package separates the formulas, the algebra, and the standards, so that each of these five logics is one application of the functor `Mixed`. The package has four modules besides this one.

1. [`many_valued_logic.mixed`](many_valued_logic/mixed.qvr.md) gives value sets, truth-value algebras, standards, the
   propositional language over a value set, and the functor `Mixed`.
2. [`many_valued_logic.kleene`](many_valued_logic/kleene.qvr.md) gives the Kleene values, the strong and weak
   operations, the two standards, and the five logics.
3. [`many_valued_logic.propositions`](many_valued_logic/propositions.qvr.md) gives propositions over a finite set of
   worlds.
4. [`many_valued_logic.algebra`](many_valued_logic/algebra.qvr.md) states the algebras as theories with models.

This module re-exports the first two under the name `many_valued_logic` and compares the five logics on particular judgments. The explanation of each re-exported declaration is in the module that defines it.

```qvr
import std.data as D
import logic as L
export import many_valued_logic.mixed as MixedLogic
export import many_valued_logic.kleene as KleeneLogic
open MixedLogic
open KleeneLogic
```



## The five logics compared

Let $p$ and $q$ be atoms and $u$ the constant for the undefined value $\tfrac12$. Since entailment in each logic is decided by enumerating the valuations of the atoms of a judgment, each verdict below is exact for its judgment. The law checkers of `logic`, in contrast, examine only the sample formulas and judgments passed to them, so a clean report supports a structural law on those samples and a reported failure refutes it. The tests check five comparisons, and the judgments that witness them are our own choices.

1. K3 has no excluded middle, since $p \vee \neg p$ is not true at $p = \tfrac12$, and it is explosive, since no valuation makes $p \wedge \neg p$ true and so $p \wedge \neg p \vdash q$ holds. In LP, excluded middle holds and explosion fails.
2. K3 is reflexive on five sample formulas, transitive on one cut, and monotone when $p \vdash p$ is weakened by each of the five formulas. LP, ST, and Bochvar's logic are reflexive on the same five formulas.
3. ST is not transitive. Both $\vdash u$ and $u \vdash q$ hold, since $u$ is tolerantly true and never strictly true, while $\vdash q$ fails, and the transitivity checker reports this last judgment. The failure uses the constant for the middle value, which lies outside the language of Cobreros et al. (2012, §3.3.1), where the relation coincides with classical consequence.
4. TS is not reflexive, since $p \vdash p$ fails at $p = \tfrac12$, and the reflexivity checker reports $p$.
5. Disjunction introduction $p \vdash p \vee q$ holds in K3 and fails in Bochvar's logic. The valuation $p = 1$, $q = \tfrac12$ satisfies the judgment in K3 and is a countermodel to it in Bochvar's logic.

A further test spot-checks five entries of the strong and weak Kleene tables.

```qvr
module K3Laws = L.Laws(K3, K3)
module LPLaws = L.Laws(LP, LP)
module STLaws = L.Laws(ST, ST)
module TSLaws = L.Laws(TS, TS)
module BochvarLaws = L.Laws(Bochvar, Bochvar)

define p() : KleeneFormulas.Formula !{} =
    return KleeneFormulas.Atom("p")

define q() : KleeneFormulas.Formula !{} =
    return KleeneFormulas.Atom("q")

define u() : KleeneFormulas.Formula !{} =
    return KleeneFormulas.Constant(Undefined)

define none() : D.List[KleeneFormulas.Formula] !{} =
    return D.Nil

define one(a : KleeneFormulas.Formula) : D.List[KleeneFormulas.Formula] !{} =
    return D.Cons(a, D.Nil)

define excluded_middle() : KleeneFormulas.Formula !{} =
    let x <- p()
    return KleeneFormulas.Or(x, KleeneFormulas.Not(x))

define contradiction() : KleeneFormulas.Formula !{} =
    let x <- p()
    return KleeneFormulas.And(x, KleeneFormulas.Not(x))

define samples() : D.List[KleeneFormulas.Formula] !{} =
    let x <- p()
    let y <- q()
    let e <- excluded_middle()
    let c <- contradiction()
    let z <- u()
    return D.Cons(x, D.Cons(y, D.Cons(e, D.Cons(c, D.Cons(z, D.Nil)))))

define k3_laws() : Bool !{} =
    let xs <- samples()
    let r <- K3Laws.reflexivity(xs)
    let x <- p()
    let y <- q()
    let both = KleeneFormulas.And(x, y)
    let cut = D.Cons((D.Cons(both, D.Nil), x, D.Cons(x, D.Nil), KleeneFormulas.Or(x, y)), D.Nil)
    let t <- K3Laws.transitivity(cut)
    let base = D.Cons((D.Cons(x, D.Nil), x), D.Nil)
    let m <- K3Laws.monotonicity(base, xs)
    let a <- L.clean[KleeneFormulas.Formula](r)
    let b <- L.clean[D.List[KleeneFormulas.Formula] * KleeneFormulas.Formula](t)
    let c <- L.clean[D.List[KleeneFormulas.Formula] * KleeneFormulas.Formula](m)
    return a && b && c

define verdicts() : Bool * Bool * Bool * Bool !{} =
    let e <- excluded_middle()
    let c <- contradiction()
    let y <- q()
    let empty <- none()
    let explosion <- one(c)
    let k3_lem <- K3.entails(empty, e)
    let lp_lem <- LP.entails(empty, e)
    let k3_explosion <- K3.entails(explosion, y)
    let lp_explosion <- LP.entails(explosion, y)
    return (k3_lem, lp_lem, k3_explosion, lp_explosion)

# ⊢ u and u ⊢ q hold in ST, and ⊢ q does not.
define st_cut() : Bool !{} =
    let z <- u()
    let y <- q()
    let empty <- none()
    let cut = D.Cons((empty, z, D.Cons(z, D.Nil), y), D.Nil)
    let found <- STLaws.transitivity(cut)
    case found
        L.Fails((D.Nil, KleeneFormulas.Atom("q"))) =>
            return true
        _ =>
            return false

# p ⊢ p fails in TS at p = 1/2.
define ts_not_reflexive() : Bool !{} =
    let xs <- samples()
    let found <- TSLaws.reflexivity(xs)
    let x <- p()
    case found
        L.Fails(a) =>
            KleeneFormulas.same_formula(a, x)
        _ =>
            return false

define st_lp_bochvar_reflexive() : Bool !{} =
    let xs <- samples()
    let r <- STLaws.reflexivity(xs)
    let s <- LPLaws.reflexivity(xs)
    let t <- BochvarLaws.reflexivity(xs)
    let a <- L.clean[KleeneFormulas.Formula](r)
    let b <- L.clean[KleeneFormulas.Formula](s)
    let c <- L.clean[KleeneFormulas.Formula](t)
    return a && b && c

# p ⊢ p ∨ q fails in Bochvar's logic and holds in K3.
define addition() : Bool * Bool !{} =
    let x <- p()
    let y <- q()
    let g <- one(x)
    let c = KleeneFormulas.Or(x, y)
    let k <- K3.entails(g, c)
    let b <- Bochvar.entails(g, c)
    return (k, b)

# The valuation p = 1, q = 1/2 is a countermodel to p ⊢ p ∨ q in Bochvar's
# logic and not in K3.
define addition_countermodel() : L.Status * L.Status !{} =
    let x <- p()
    let y <- q()
    let m = KleeneFormulas.Assign(D.Cons(("p", True), D.Cons(("q", Undefined), D.Nil)), False)
    let g <- one(x)
    let c = KleeneFormulas.Or(x, y)
    let k <- K3.satisfies(m, g, c)
    let b <- Bochvar.satisfies(m, g, c)
    return (k, b)

test "K3 is reflexive, transitive and monotone on its samples" =
    expect k3_laws()

test "K3 has no excluded middle and is explosive; LP the reverse" =
    expect verdicts() == (false, true, true, false)

test "ST, LP and Bochvar's logic are reflexive on the samples" =
    expect st_lp_bochvar_reflexive()

test "ST is not transitive: the undefined constant breaks the cut" =
    expect st_cut()

test "TS is not reflexive" =
    expect ts_not_reflexive()

test "disjunction introduction holds in K3 and fails in Bochvar's logic" =
    expect addition() == (true, false)
    expect addition_countermodel() == (L.Satisfied, L.Unsatisfied)

test "five entries of the strong and weak Kleene tables" =
    expect StrongKleene.conj(Undefined, True) == Undefined
    expect StrongKleene.disj(Undefined, False) == Undefined
    expect StrongKleene.neg(Undefined) == Undefined
    expect WeakKleene.disj(True, Undefined) == Undefined
    expect StrongKleene.disj(True, Undefined) == True
```

## References

- Bochvar, D. A. (1981). On a three-valued logical calculus and its application to the analysis of the paradoxes of the classical extended functional calculus (M. Bergmann, Trans.). *History and Philosophy of Logic*, 2(1–2), 87–112. [doi:10.1080/01445348108837023](https://doi.org/10.1080/01445348108837023)
- Cobreros, P., Égré, P., Ripley, D., & van Rooij, R. (2012). Tolerant, classical, strict. *Journal of Philosophical Logic*, 41(2), 347–385. [doi:10.1007/s10992-010-9165-z](https://doi.org/10.1007/s10992-010-9165-z)
- Kleene, S. C. (1938). On notation for ordinal numbers. *Journal of Symbolic Logic*, 3(4), 150–155. [doi:10.2307/2267778](https://doi.org/10.2307/2267778)
- Priest, G. (1979). The logic of paradox. *Journal of Philosophical Logic*, 8(1), 219–241. [doi:10.1007/BF00258428](https://doi.org/10.1007/BF00258428)

## Package references

- Beaver, D., & Krahmer, E. (2001). A partial account of presupposition projection. *Journal of Logic, Language and Information*, 10(2), 147–182. [doi:10.1023/A:1008371413822](https://doi.org/10.1023/A:1008371413822)
  Cited in [`many_valued_logic.propositions`](many_valued_logic/propositions.qvr.md).
- Bochvar, D. A. (1981). On a three-valued logical calculus and its application to the analysis of the paradoxes of the classical extended functional calculus (M. Bergmann, Trans.). *History and Philosophy of Logic*, 2(1–2), 87–112. [doi:10.1080/01445348108837023](https://doi.org/10.1080/01445348108837023)
  Cited in [`many_valued_logic`](many_valued_logic.qvr.md).
- Cobreros, P., Égré, P., Ripley, D., & van Rooij, R. (2012). Tolerant, classical, strict. *Journal of Philosophical Logic*, 41(2), 347–385. [doi:10.1007/s10992-010-9165-z](https://doi.org/10.1007/s10992-010-9165-z)
  Cited in [`many_valued_logic`](many_valued_logic.qvr.md).
- Kleene, S. C. (1938). On notation for ordinal numbers. *Journal of Symbolic Logic*, 3(4), 150–155. [doi:10.2307/2267778](https://doi.org/10.2307/2267778)
  Cited in [`many_valued_logic`](many_valued_logic.qvr.md).
- Priest, G. (1979). The logic of paradox. *Journal of Philosophical Logic*, 8(1), 219–241. [doi:10.1007/BF00258428](https://doi.org/10.1007/BF00258428)
  Cited in [`many_valued_logic`](many_valued_logic.qvr.md).
