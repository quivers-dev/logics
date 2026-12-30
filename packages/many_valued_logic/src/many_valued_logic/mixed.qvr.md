---
title: "Truth-value algebras, standards, and mixed consequence"
description: "Signatures for finite value sets, truth-value algebras, and standards, the propositional language over a value set, and the functor that builds a mixed consequence relation from them."
---

A many-valued propositional logic is fixed by a value set, an algebra that interprets the connectives, and a standard each for premises and conclusions, which can vary independently. This module defines these parts, from which [`many_valued_logic`](../many_valued_logic.qvr.md) builds its logics, together with the formulas over a value set and the functor `Mixed` that combines them into a consequence relation.

## Values and algebras

Three signatures state what a client provides. `ValueSet` gives a finite set of truth values as a list, with an equality on them. `TruthValues` gives the operations `neg`, `conj`, and `disj` that interpret negation, conjunction, and disjunction. `Standard` gives a predicate `designated` that picks out the values a premise or a conclusion must take.

`DeMorganValues` adds to `TruthValues` the constants `bottom` and `top` and eight laws of a bounded [De Morgan algebra](https://ncatlab.org/nlab/show/De+Morgan+algebra):

$$
\begin{gathered}
\neg\neg x = x, \qquad \neg(x \wedge y) = \neg x \vee \neg y, \qquad x \wedge y = y \wedge x, \qquad x \wedge (x \vee y) = x, \\
(x \wedge y) \wedge z = x \wedge (y \wedge z), \qquad x \wedge (y \vee z) = (x \wedge y) \vee (x \wedge z), \qquad \bot \vee x = x, \qquad \top \wedge x = x.
\end{gathered}
$$

With involution and the De Morgan law, these equations give the dual laws for disjunction, and so the eight laws axiomatize bounded De Morgan algebras. The theories below state the dual laws explicitly, which is useful when a model is checked, and they separate the laws that the weak Kleene tables also satisfy from those that fail for them. The view `lattice_laws` reads the equations of `DeMorgan` in `DeMorganValues` by sending meet to conjunction and join to disjunction, and so the signature takes its laws from the theory. The [models of the Kleene tables](algebra.qvr.md) are models of these same theories.

Since the values are finite, the strict loader `quivers.dsl.load` checks each law at every assignment of values to its variables when a module is ascribed this signature. It refuses an algebra that violates a law, and it reports the law and the assignment. `qvr test` checks the same laws when it loads the module. The host checks of the package load every module with the strict loader, and so the laws are established for each module to which the package ascribes the signature.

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

#! Two semilattice operations on the same carrier.
export theory Bisemilattice
    sorts V
    operations
        meet : V, V -> V
        join : V, V -> V
    equations
        meet_assoc : meet(meet(x, y), z) = meet(x, meet(y, z))
        join_assoc : join(join(x, y), z) = join(x, join(y, z))
        meet_comm : meet(x, y) = meet(y, x)
        join_comm : join(x, y) = join(y, x)
        meet_idem : meet(x, x) = x
        join_idem : join(x, x) = x

#! An involution that interchanges the operations.
export theory Involutive
    include Bisemilattice
    operations
        neg : V -> V
    equations
        involution : neg(neg(x)) = x
        neg_meet : neg(meet(x, y)) = join(neg(x), neg(y))
        neg_join : neg(join(x, y)) = meet(neg(x), neg(y))

#! The two semilattice operations satisfy absorption.
export theory Lattice
    include Bisemilattice
    equations
        meet_absorb : meet(x, join(x, y)) = x
        join_absorb : join(x, meet(x, y)) = x

#! A bounded distributive lattice with a De Morgan involution.
export theory DeMorgan
    include Lattice + Involutive over Bisemilattice
    operations
        bottom : V
        top : V
    equations
        lower_bound : join(bottom, x) = x
        upper_bound : meet(top, x) = x
        distributivity : meet(x, join(y, z)) = join(meet(x, y), meet(x, z))

#! Truth values that form a De Morgan algebra.
export signature DeMorganValues
    include TruthValues
    define bottom() : Value !{}
    define top() : Value !{}

view lattice_laws : DeMorgan -> DeMorganValues
    V => Value
    neg => neg
    meet => conj
    join => disj
    bottom => bottom
    top => top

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

with a constant $c_v$ for each value. The language has no conditional connective. It depends on the value set alone, so that logics that differ only in their algebra share their formulas.

The functor `Propositional(V)` exports the formulas together with the following operations, all of which are pure.

- `same_formula(a, b)` is syntactic equality. It is the derived fold of `a` into a test on `b`, since the value of a constant is compared with the equality of the value set, which a derived equality cannot use. Each clause of the fold returns the test that accepts a formula with the same outermost constructor whose immediate subformulas pass the tests built from the corresponding subformulas of `a`, and so the test for `a` accepts exactly the formulas built as `a` is.
- A valuation `Assign(entries, other)` lists values for finitely many atoms and gives every other atom the value `other`, so that it is total. `lookup(m, name)` returns the first value listed for `name`, or `other` when none is listed.
- `atoms(premises, conclusion)` lists the atoms of a judgment once each, by the derived fold of each formula and a fold over the premises.
- `valuations(names)` lists one valuation for each function from the atoms `names` to $V$, with the first atom varying slowest and every unlisted atom taking the first value of $V$. For $k$ distinct atoms it returns $|V|^k$ valuations, and for a value set with no values it returns none.

```qvr
#! The propositional language over a set of truth values.
export module Propositional(V : ValueSet)
    export family Formula : Type
        constructor Atom : String -> Formula
        constructor Constant : V.Value -> Formula
        constructor Not : Formula -> Formula
        constructor And : Formula, Formula -> Formula
        constructor Or : Formula, Formula -> Formula

    deriving (Fold) for Formula

    # A formula as the test that another formula is built the same way.
    family Match : Type = Formula -> Bool !{}

    export define same_formula(a : Formula, b : Formula) : Bool !{} =
        let matches <- Formula.fold[Match](atom, constant, negation, conjunction, disjunction, a)
        matches(b)
    where
        define atom(p : String) : Match !{} =
            return here
        where
            define here(c : Formula) : Bool !{} =
                case c
                    Atom(q) =>
                        return p == q
                    _ =>
                        return false
        define constant(v : V.Value) : Match !{} =
            return here
        where
            define here(c : Formula) : Bool !{} =
                case c
                    Constant(w) =>
                        V.same_value(v, w)
                    _ =>
                        return false
        define negation(x : Match) : Match !{} =
            return here
        where
            define here(c : Formula) : Bool !{} =
                case c
                    Not(y) =>
                        x(y)
                    _ =>
                        return false
        define conjunction(x : Match, y : Match) : Match !{} =
            return here
        where
            define here(c : Formula) : Bool !{} =
                case c
                    And(z, w) =>
                        let l <- x(z)
                        let r <- y(w)
                        return l && r
                    _ =>
                        return false
        define disjunction(x : Match, y : Match) : Match !{} =
            return here
        where
            define here(c : Formula) : Bool !{} =
                case c
                    Or(z, w) =>
                        let l <- x(z)
                        let r <- y(w)
                        return l && r
                    _ =>
                        return false

    #! Values for finitely many atoms, and the value of every other atom.
    export family Valuation : Type
        constructor Assign : D.List[String * V.Value], V.Value -> Valuation

    export define lookup(m : Valuation, name : String) : V.Value !{} =
        let Assign(entries, other) = m
        let found <- D.lookup[String, V.Value](D.eq_string, name, entries)
        D.option_get_or[V.Value](found, other)

    # A formula as the step that adds its atoms, left to right, to those
    # already collected.
    family Collect : Type = D.List[String] -> D.List[String] !{}

    define atoms_of(a : Formula, acc : D.List[String]) : D.List[String] !{} =
        let add <- Formula.fold[Collect](atom, constant, negation, both, both, a)
        add(acc)
    where
        define atom(p : String) : Collect !{} =
            return add
        where
            define add(seen : D.List[String]) : D.List[String] !{} =
                let known <- D.member[String](D.eq_string, p, seen)
                if known then
                    return seen
                else
                    return D.Cons(p, seen)
        define constant(v : V.Value) : Collect !{} =
            return unchanged
        where
            define unchanged(seen : D.List[String]) : D.List[String] !{} =
                return seen
        define negation(x : Collect) : Collect !{} =
            return x
        define both(x : Collect, y : Collect) : Collect !{} =
            return add
        where
            define add(seen : D.List[String]) : D.List[String] !{} =
                let left <- x(seen)
                y(left)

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

We fix an algebra, a premise standard $P$, and a conclusion standard $C$, and we write $[\![A]\!]_M$ for the value of a formula $A$ in a valuation $M$, computed by the derived fold of $A$ into the operations of the algebra. A valuation $M$ satisfies $\Gamma \vdash A$ when, if every premise takes a value in $P$, the conclusion takes a value in $C$:

$$
M \vDash \Gamma \vdash A \iff \bigl(\forall B \in \Gamma.\ [\![B]\!]_M \in P\bigr) \Rightarrow [\![A]\!]_M \in C,
$$

and $\Gamma \vdash A$ holds when every valuation of its atoms satisfies it.

The functor `Mixed(S, V, Premise, Conclusion)` takes a value set, an algebra, and two standards, all over the same family of values, and implements the entailment and satisfaction interfaces of `logic`. It requires only `TruthValues` of the algebra, so the consequence relation is defined whether or not the algebra satisfies the laws of `DeMorganValues`. Its operations are pure and have the following contracts.

- `value(m, a)` is $[\![a]\!]_m$. Every formula has a value in every valuation.
- `satisfies(m, premises, conclusion)` returns `L.Satisfied` or `L.Unsatisfied` according to the displayed condition, and never `L.NoValue`.
- `entails(premises, conclusion)` is true when every valuation of the atoms of the judgment satisfies it. The verdict is a Boolean, decided by the truth table, so it either holds or is refuted, and `holds` and `refuted` read it accordingly. Over a value set with no values, there are no valuations and `entails` is true of every judgment.
- `single`, `weakenings`, and `cuts` are the list-context operations of `L.ListContexts`, and contexts are lists of formulas.

The checks over premises and over valuations use `all` from the standard library, which stops at the first failure.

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
        P.Formula.fold[V.Value](atom, constant, V.neg, V.conj, V.disj, a)
    where
        define atom(p : String) : V.Value !{} =
            P.lookup(m, p)
        define constant(v : V.Value) : V.Value !{} =
            return v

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

The tests instantiate the functor at the two Boolean values, with the Boolean operations and with truth as the standard on both sides. The first test checks that `valuations` returns four valuations for two atoms, that the second of them assigns false to the first atom and true to the second, and that an atom without an entry takes the first value, false.

By the definition above, mixed consequence at this instance is classical two-valued consequence. The second test checks three judgments against that reading: excluded middle and explosion hold, and $p \vee q \vdash p$ does not. Classical logic enters this package only as this instance. A proof calculus and a countermodel interface for it are in the sibling `classical_logic` package.

The third test checks that `same_formula` equates $p \wedge q$ with itself and distinguishes it from $p \wedge p$ and from $q \wedge q$, which differ from it in one conjunct each.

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

define conjunct_equality() : Bool !{} =
    let p = BitFormulas.Atom("p")
    let q = BitFormulas.Atom("q")
    let same <- BitFormulas.same_formula(BitFormulas.And(p, q), BitFormulas.And(p, q))
    let right <- BitFormulas.same_formula(BitFormulas.And(p, q), BitFormulas.And(p, p))
    let left <- BitFormulas.same_formula(BitFormulas.And(p, q), BitFormulas.And(q, q))
    return same && not right && not left

test "syntactic equality compares both conjuncts" =
    expect conjunct_equality()
```
