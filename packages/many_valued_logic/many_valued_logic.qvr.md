---
title: "Many-valued propositional logics"
description: "K3, LP, ST, TS, and Bochvar logic, each built from a truth-value algebra and premise and conclusion standards by one functor."
---

A many-valued logic gives a formula one of several truth values, and its consequence relation says which values the
premises and the conclusion of a valid judgment must take. Logics of this kind differ in two independent ways: in the
algebra of truth values that interprets the connectives, and in the *standards* a premise and a conclusion must meet.
Strong Kleene logic K3, whose connectives are those of [Kleene (1938)](https://doi.org/10.2307/2267778), requires every
premise and the conclusion to be true. The logic of paradox LP of
[Priest (1979)](https://doi.org/10.1007/BF00258428) requires only that none of them be false. The mixed logics ST and TS of
[Cobreros, Égré, Ripley and van Rooij (2012)](https://doi.org/10.1007/s10992-010-9165-z) take the strict standard on
one side of the turnstile and the tolerant one on the other. The logic of [Bochvar (1981)](https://doi.org/10.1080/01445348108837023), first published in 1938, keeps the standards
of K3 and changes the algebra, so that a compound with an undefined part is itself undefined.

This module separates the formulas, the algebra and the standards, so that each of these five logics is one
application of the functor `Mixed`.

## Values and algebras

`ValueSet` gives a finite set of truth values with an equality. `TruthValues` gives the operations that interpret
negation, conjunction and disjunction. `DeMorganValues` adds four laws of a
[De Morgan algebra](https://ncatlab.org/nlab/show/De+Morgan+algebra):

$$
\neg\neg x = x, \qquad \neg(x \wedge y) = \neg x \vee \neg y, \qquad x \wedge y = y \wedge x, \qquad x \wedge (x \vee y) = x.
$$

The values are finite, so the strict loader `quivers.dsl.load` checks each law at every assignment of values to its
variables when a module is ascribed this signature, and refuses an algebra that violates one, naming the law and the
assignment. The command line runner does not perform this check.

A `Standard` designates the values a premise or a conclusion must take.

```qvr
import std.data as D
import logic as L

#! A finite set of truth values.
export signature ValueSet
    family Value : Type
    define values() : D.List[Value] !{}
    define same_value(a : Value, b : Value) : Bool !{}

#! The operations that interpret the connectives.
export signature TruthValues
    family Value : Type
    define neg(a : Value) : Value !{}
    define conj(a : Value, b : Value) : Value !{}
    define disj(a : Value, b : Value) : Value !{}

#! Truth values that form a De Morgan algebra.
export signature DeMorganValues
    include TruthValues
    equations
        involution : neg(neg(x)) = x
        de_morgan : neg(conj(x, y)) = disj(neg(x), neg(y))
        conj_commutes : conj(x, y) = conj(y, x)
        absorption : conj(x, disj(x, y)) = x

#! The values a premise or a conclusion must take.
export signature Standard
    family Value : Type
    define designated(v : Value) : Bool !{}
```

## Formulas and valuations

The formulas over a value set $V$ are

$$
A, B ::= p \mid c_v \mid \neg A \mid A \wedge B \mid A \vee B \qquad (v \in V),
$$

with a constant $c_v$ for each value. The language depends on the value set and not on the algebra, so that logics
that differ only in their algebra share their formulas.

A valuation lists values for finitely many atoms and gives every other atom one stated value, so that it is total.
`atoms` lists the atoms of a judgment once each, and `valuations` lists every valuation of a list of atoms: one for
each function from the atoms to $V$, with every other atom taking the first value of $V$. Both recurse on lists.

```qvr
#! The propositional language over a set of truth values.
export module Propositional(V : ValueSet)
    export family Formula : Type
        constructor Atom : String -> Formula
        constructor Constant : V.Value -> Formula
        constructor Not : Formula -> Formula
        constructor And : Formula * Formula -> Formula
        constructor Or : Formula * Formula -> Formula

    export define same_formula(a : Formula, b : Formula) : Bool !{} =
        case (a, b)
            (Atom(p), Atom(q)) =>
                return p == q
            (Constant(v), Constant(w)) =>
                V.same_value(v, w)
            (Not(x), Not(y)) =>
                same_formula(x, y)
            (And(x, y), And(z, w)) =>
                let l <- same_formula(x, z)
                let r <- same_formula(y, w)
                return l && r
            (Or(x, y), Or(z, w)) =>
                let l <- same_formula(x, z)
                let r <- same_formula(y, w)
                return l && r
            _ =>
                return false

    #! Values for finitely many atoms, and the value of every other atom.
    export family Valuation : Type
        constructor Assign : D.List[String * V.Value] * V.Value -> Valuation

    export define lookup(m : Valuation, name : String) : V.Value !{} =
        let Assign(entries, other) = m
        find(entries, other, name)
    where
        define find(rest : D.List[String * V.Value], default : V.Value, n : String) : V.Value !{} =
            case rest
                D.Nil =>
                    return default
                D.Cons((p, v), more) =>
                    if p == n then
                        return v
                    else
                        find(more, default, n)

    define atoms_of(a : Formula, acc : D.List[String]) : D.List[String] !{} =
        case a
            Atom(p) =>
                let seen <- D.member[String](D.eq_string, p, acc)
                if seen then
                    return acc
                else
                    return D.Cons(p, acc)
            Constant(_) =>
                return acc
            Not(x) =>
                atoms_of(x, acc)
            And(x, y) =>
                let left <- atoms_of(x, acc)
                atoms_of(y, left)
            Or(x, y) =>
                let left <- atoms_of(x, acc)
                atoms_of(y, left)

    #! The atoms of a judgment, each once.
    export define atoms(premises : D.List[Formula], conclusion : Formula) : D.List[String] !{} =
        let start <- atoms_of(conclusion, D.Nil)
        collect(premises, start)
    where
        define collect(rest : D.List[Formula], acc : D.List[String]) : D.List[String] !{} =
            case rest
                D.Nil =>
                    return acc
                D.Cons(x, more) =>
                    let next <- atoms_of(x, acc)
                    collect(more, next)

    #! Every valuation of the given atoms; every other atom takes the first
    #! value. A value set with no values has no valuations.
    export define valuations(names : D.List[String]) : D.List[Valuation] !{} =
        let vs <- V.values()
        case vs
            D.Cons(first, _) =>
                let rows <- assignments(names, vs)
                wrap(rows, first)
            D.Nil =>
                return D.Nil
    where
        define wrap(rows : D.List[D.List[String * V.Value]], other : V.Value) : D.List[Valuation] !{} =
            case rows
                D.Nil =>
                    return D.Nil
                D.Cons(r, rest) =>
                    let more <- wrap(rest, other)
                    return D.Cons(Assign(r, other), more)

    define assignments(names : D.List[String], vs : D.List[V.Value]) : D.List[D.List[String * V.Value]] !{} =
        case names
            D.Nil =>
                return D.Cons(D.Nil, D.Nil)
            D.Cons(p, rest) =>
                let tails <- assignments(rest, vs)
                extend(p, vs, tails)

    define extend(p : String, vs : D.List[V.Value], tails : D.List[D.List[String * V.Value]]) : D.List[D.List[String * V.Value]] !{} =
        case vs
            D.Nil =>
                return D.Nil
            D.Cons(v, more) =>
                let rest <- extend(p, more, tails)
                let here <- prefix(p, v, tails)
                D.append[D.List[String * V.Value]](here, rest)

    define prefix(p : String, v : V.Value, tails : D.List[D.List[String * V.Value]]) : D.List[D.List[String * V.Value]] !{} =
        case tails
            D.Nil =>
                return D.Nil
            D.Cons(t, rest) =>
                let more <- prefix(p, v, rest)
                return D.Cons(D.Cons((p, v), t), more)
```

## Mixed consequence

Fix an algebra, a premise standard $P$ and a conclusion standard $C$. A valuation $M$ satisfies $\Gamma \vdash A$ when,
if every premise takes a value in $P$, the conclusion takes a value in $C$:

$$
M \vDash \Gamma \vdash A \iff \bigl(\forall B \in \Gamma.\ [\![B]\!]_M \in P\bigr) \Rightarrow [\![A]\!]_M \in C,
$$

and $\Gamma \vdash A$ holds when every valuation of its atoms satisfies it. Every formula has a value in every
valuation, so satisfaction is never without value. The verdict is a Boolean, decided by the truth table: it holds or it
is refuted. Contexts are lists.

```qvr
#! Mixed consequence: premises meet one standard and the conclusion another,
#! in every valuation.
export module Mixed(S : ValueSet, V : TruthValues with family Value = S.Value, Premise : Standard with family Value = S.Value, Conclusion : Standard with family Value = S.Value)
    module P = Propositional(S)
    module Lists = L.ListContexts(P)
    export family Formula : Type = P.Formula
    export family Context : Type = D.List[P.Formula]
    export family Verdict : Type = Bool
    export family Model : Type = P.Valuation
    export family Value : Type = V.Value

    export define same_formula(a : P.Formula, b : P.Formula) : Bool !{} =
        P.same_formula(a, b)

    export define value(m : P.Valuation, a : P.Formula) : V.Value !{} =
        case a
            P.Atom(p) =>
                P.lookup(m, p)
            P.Constant(v) =>
                return v
            P.Not(x) =>
                let v <- value(m, x)
                V.neg(v)
            P.And(x, y) =>
                let v <- value(m, x)
                let w <- value(m, y)
                V.conj(v, w)
            P.Or(x, y) =>
                let v <- value(m, x)
                let w <- value(m, y)
                V.disj(v, w)

    export define satisfies(m : P.Valuation, premises : D.List[P.Formula], conclusion : P.Formula) : L.Status !{} =
        let met <- all_met(m, premises)
        let v <- value(m, conclusion)
        let ok <- Conclusion.designated(v)
        if met && not ok then
            return L.Unsatisfied
        else
            return L.Satisfied

    define all_met(m : P.Valuation, premises : D.List[P.Formula]) : Bool !{} =
        case premises
            D.Nil =>
                return true
            D.Cons(x, rest) =>
                let v <- value(m, x)
                let ok <- Premise.designated(v)
                if ok then
                    all_met(m, rest)
                else
                    return false

    export define entails(premises : D.List[P.Formula], conclusion : P.Formula) : Bool !{} =
        let names <- P.atoms(premises, conclusion)
        let ms <- P.valuations(names)
        everywhere(ms, premises, conclusion)

    define everywhere(ms : D.List[P.Valuation], premises : D.List[P.Formula], conclusion : P.Formula) : Bool !{} =
        case ms
            D.Nil =>
                return true
            D.Cons(m, rest) =>
                let status <- satisfies(m, premises, conclusion)
                case status
                    L.Satisfied =>
                        everywhere(rest, premises, conclusion)
                    _ =>
                        return false

    export define holds(v : Bool) : Bool !{} =
        return v

    export define refuted(v : Bool) : Bool !{} =
        return not v

    export define single(a : P.Formula) : D.List[P.Formula] !{} =
        Lists.single(a)

    export define weakenings(g : D.List[P.Formula], a : P.Formula) : D.List[D.List[P.Formula]] !{} =
        Lists.weakenings(g, a)

    export define cuts(outer : D.List[P.Formula], a : P.Formula, inner : D.List[P.Formula]) : D.List[D.List[P.Formula]] !{} =
        Lists.cuts(outer, a, inner)
```

## The Kleene values and five logics

The three values are ordered $0 < \tfrac12 < 1$, written `False`, `Undefined` and `True`. The strong Kleene
operations are

$$
\neg x = 1 - x, \qquad x \wedge y = \min(x, y), \qquad x \vee y = \max(x, y),
$$

and they form a De Morgan algebra, which `StrongKleene` is ascribed. The weak Kleene operations agree with them on
$\{0, 1\}$ and give $\tfrac12$ whenever an operand is $\tfrac12$. They are not a De Morgan algebra: absorption fails at
$x = 0$, $y = \tfrac12$, where $x \wedge (x \vee y) = \tfrac12 \neq x$. Ascribing them `DeMorganValues` is refused by
the strict loader for that reason, so `WeakKleene` is ascribed only `TruthValues`.

The strict standard designates $\{1\}$ and the tolerant standard $\{\tfrac12, 1\}$. Then

$$
\mathrm{K3} = \mathrm{Mixed}(s, s), \quad \mathrm{LP} = \mathrm{Mixed}(t, t), \quad \mathrm{ST} = \mathrm{Mixed}(s, t),
\quad \mathrm{TS} = \mathrm{Mixed}(t, s)
$$

over the strong Kleene operations, and Bochvar's logic is $\mathrm{Mixed}(s, s)$ over the weak ones.

```qvr
#! The three Kleene values.
export family Kleene : Type deriving (Eq, Show)
    constructor False : Kleene
    constructor Undefined : Kleene
    constructor True : Kleene

family KleeneValue : Type = Kleene

define rank(v : Kleene) : Int !{} =
    case v
        False =>
            return 0
        Undefined =>
            return 1
        True =>
            return 2

#! The three values, in order.
export module KleeneSet : ValueSet
    export family Value : Type = KleeneValue
    export define values() : D.List[Kleene] !{} =
        return D.Cons(False, D.Cons(Undefined, D.Cons(True, D.Nil)))
    export define same_value(a : Kleene, b : Kleene) : Bool !{} =
        return a == b

#! The strong Kleene operations.
export module StrongKleene : DeMorganValues
    export family Value : Type = KleeneValue
    export define neg(a : Kleene) : Kleene !{} =
        case a
            False =>
                return True
            Undefined =>
                return Undefined
            True =>
                return False
    export define conj(a : Kleene, b : Kleene) : Kleene !{} =
        let x <- rank(a)
        let y <- rank(b)
        if x <= y then
            return a
        else
            return b
    export define disj(a : Kleene, b : Kleene) : Kleene !{} =
        let x <- rank(a)
        let y <- rank(b)
        if x >= y then
            return a
        else
            return b

#! The weak Kleene operations: an undefined operand makes the compound
#! undefined.
export module WeakKleene : TruthValues
    export family Value : Type = KleeneValue
    export define neg(a : Kleene) : Kleene !{} =
        StrongKleene.neg(a)
    export define conj(a : Kleene, b : Kleene) : Kleene !{} =
        if a == Undefined || b == Undefined then
            return Undefined
        else
            StrongKleene.conj(a, b)
    export define disj(a : Kleene, b : Kleene) : Kleene !{} =
        if a == Undefined || b == Undefined then
            return Undefined
        else
            StrongKleene.disj(a, b)

#! Only the true value.
export module Strict : Standard
    export family Value : Type = KleeneValue
    export define designated(v : Kleene) : Bool !{} =
        return v == True

#! Every value but the false one.
export module Tolerant : Standard
    export family Value : Type = KleeneValue
    export define designated(v : Kleene) : Bool !{} =
        return v != False

#! Strong Kleene logic.
export module K3 = Mixed(KleeneSet, StrongKleene, Strict, Strict)

#! The logic of paradox.
export module LP = Mixed(KleeneSet, StrongKleene, Tolerant, Tolerant)

#! Strict premises, tolerant conclusions.
export module ST = Mixed(KleeneSet, StrongKleene, Strict, Tolerant)

#! Tolerant premises, strict conclusions.
export module TS = Mixed(KleeneSet, StrongKleene, Tolerant, Strict)

#! Bochvar's logic: weak Kleene operations, strict standards.
export module Bochvar = Mixed(KleeneSet, WeakKleene, Strict, Strict)

#! The formulas the five logics share.
export module KleeneFormulas = Propositional(KleeneSet)
```

## The five logics compared

Let $p, q$ be atoms and $u$ the constant for $\tfrac12$. K3 has no excluded middle ($\nvdash p \vee \neg p$, false at
$p = \tfrac12$) and is explosive ($p \wedge \neg p \vdash q$, since no valuation makes $p \wedge \neg p$ true). In LP, excluded middle holds and explosion fails. ST is reflexive and not transitive: $\vdash u$ and $u \vdash q$ hold, since $u$ is tolerantly true and
never strictly true, while $\vdash q$ fails. TS is not reflexive: $p \vdash p$ fails at $p = \tfrac12$. Disjunction
introduction $p \vdash p \vee q$ holds in K3 and fails in Bochvar's logic at $p = 1$, $q = \tfrac12$.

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

module K3Verdicts = L.VerdictLaws(K3)

define k3_verdicts_exclusive() : Bool !{} =
    let e <- excluded_middle()
    let empty <- none()
    let v <- K3.entails(empty, e)
    let w <- K3.entails(D.Cons(e, D.Nil), e)
    let found <- K3Verdicts.exclusive(D.Cons(v, D.Cons(w, D.Nil)))
    L.clean[Bool](found)

test "no verdict both holds and is refuted" =
    expect k3_verdicts_exclusive()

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

test "the strong Kleene operations are the minimum and maximum" =
    expect StrongKleene.conj(Undefined, True) == Undefined
    expect StrongKleene.disj(Undefined, False) == Undefined
    expect StrongKleene.neg(Undefined) == Undefined
    expect WeakKleene.disj(True, Undefined) == Undefined
    expect StrongKleene.disj(True, Undefined) == True
```
