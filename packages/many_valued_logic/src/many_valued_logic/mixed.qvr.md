---
title: "Truth-value algebras, standards and mixed consequence"
description: "Signatures for finite value sets, truth-value algebras and standards, the propositional language over a value set, and the functor that builds a mixed consequence relation from them."
---

This module gives the parts from which [`many_valued_logic`](../many_valued_logic.qvr.md) builds its logics: value
sets, the algebras that interpret the connectives, the standards a premise and a conclusion must meet, the formulas
over a value set, and the functor `Mixed` that combines them into a consequence relation.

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
each function from the atoms to $V$, with every other atom taking the first value of $V$. `atoms` recurses on each
formula and folds over the premises, and `valuations` folds over the atoms. Equality of formulas recurses on them,
since a constant's value is compared with the value set's own equality, which a derived equality cannot use.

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
        let found <- D.lookup[String, V.Value](D.eq_string, name, entries)
        D.option_get_or[V.Value](found, other)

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
        D.fold_left[Formula, D.List[String]](collect, start, premises)
    where
        define collect(acc : D.List[String], x : Formula) : D.List[String] !{} =
            atoms_of(x, acc)

    #! Every valuation of the given atoms; every other atom takes the first
    #! value. A value set with no values has no valuations.
    export define valuations(names : D.List[String]) : D.List[Valuation] !{} =
        let vs <- V.values()
        case vs
            D.Cons(first, _) =>
                let rows <- assignments(names, vs)
                D.List.map[D.List[String * V.Value], Valuation](r -> Assign(r, first), rows)
            D.Nil =>
                return D.Nil

    # Every function from the atoms to the values, the first atom varying
    # slowest.
    define assignments(names : D.List[String], vs : D.List[V.Value]) : D.List[D.List[String * V.Value]] !{} =
        let backwards <- D.reverse[String](names)
        D.fold_left[String, D.List[D.List[String * V.Value]]](extend, D.Cons(D.Nil, D.Nil), backwards)
    where
        define extend(tails : D.List[D.List[String * V.Value]], p : String) : D.List[D.List[String * V.Value]] !{} =
            let each <- D.List.map[V.Value, D.List[D.List[String * V.Value]]](at, vs)
            D.concat[D.List[String * V.Value]](each)
        where
            define at(v : V.Value) : D.List[D.List[String * V.Value]] !{} =
                D.List.map[D.List[String * V.Value], D.List[String * V.Value]](t -> D.Cons((p, v), t), tails)
```

## Mixed consequence

Fix an algebra, a premise standard $P$ and a conclusion standard $C$. A valuation $M$ satisfies $\Gamma \vdash A$ when,
if every premise takes a value in $P$, the conclusion takes a value in $C$:

$$
M \vDash \Gamma \vdash A \iff \bigl(\forall B \in \Gamma.\ [\![B]\!]_M \in P\bigr) \Rightarrow [\![A]\!]_M \in C,
$$

and $\Gamma \vdash A$ holds when every valuation of its atoms satisfies it. Every formula has a value in every
valuation, so satisfaction is never without value. The verdict is a Boolean, decided by the truth table: it holds or it
is refuted. Contexts are lists. The value of a formula recurses on it, and the checks over premises and valuations are
the standard library's `all`, which stops at the first failure.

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
        D.all[P.Formula](met, premises)
    where
        define met(x : P.Formula) : Bool !{} =
            let v <- value(m, x)
            Premise.designated(v)

    export define entails(premises : D.List[P.Formula], conclusion : P.Formula) : Bool !{} =
        let names <- P.atoms(premises, conclusion)
        let ms <- P.valuations(names)
        everywhere(ms, premises, conclusion)

    define everywhere(ms : D.List[P.Valuation], premises : D.List[P.Formula], conclusion : P.Formula) : Bool !{} =
        D.all[P.Valuation](satisfied, ms)
    where
        define satisfied(m : P.Valuation) : Bool !{} =
            let status <- satisfies(m, premises, conclusion)
            return status == L.Satisfied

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

## Tests

Over the two Boolean values, `valuations` lists one valuation for each function from the atoms to the values, the first
atom varying slowest, and an atom without an entry takes the first value. Mixed consequence over the Boolean operations
with both standards strict is classical consequence.

```qvr
family Bit : Type = Bool

module Bits : ValueSet
    export family Value : Type = Bit
    export define values() : D.List[Bool] !{} =
        return D.Cons(false, D.Cons(true, D.Nil))
    export define same_value(a : Bool, b : Bool) : Bool !{} =
        return a == b

module Boolean : TruthValues
    export family Value : Type = Bit
    export define neg(a : Bool) : Bool !{} =
        return not a
    export define conj(a : Bool, b : Bool) : Bool !{} =
        return a && b
    export define disj(a : Bool, b : Bool) : Bool !{} =
        return a || b

module Truth : Standard
    export family Value : Type = Bit
    export define designated(v : Bool) : Bool !{} =
        return v

module Classical = Mixed(Bits, Boolean, Truth, Truth)
module BitFormulas = Propositional(Bits)

define valuation_order() : Bool !{} =
    let ms <- BitFormulas.valuations(D.Cons("p", D.Cons("q", D.Nil)))
    let n <- D.length[BitFormulas.Valuation](ms)
    let second <- D.nth[BitFormulas.Valuation](ms, 1)
    case second
        D.Some(m) =>
            let p <- BitFormulas.lookup(m, "p")
            let q <- BitFormulas.lookup(m, "q")
            let r <- BitFormulas.lookup(m, "r")
            return n == 4 && not p && q && not r
        D.None =>
            return false

define classical() : Bool !{} =
    let p = BitFormulas.Atom("p")
    let q = BitFormulas.Atom("q")
    let excluded <- Classical.entails(D.Nil, BitFormulas.Or(p, BitFormulas.Not(p)))
    let explosion <- Classical.entails(D.Cons(BitFormulas.And(p, BitFormulas.Not(p)), D.Nil), q)
    let converse <- Classical.entails(D.Cons(BitFormulas.Or(p, q), D.Nil), p)
    return excluded && explosion && not converse

test "valuations list every function from the atoms to the values" =
    expect valuation_order()

test "mixed consequence over the Boolean values is classical" =
    expect classical()
```
