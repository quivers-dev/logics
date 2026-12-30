---
title: "Vocabularies and models"
description: "Vocabularies of typed constants and finite models with worlds and entities."
---

A formula of higher-order logic has a truth value only relative to a model, and a model can interpret a constant only at the type that a vocabulary gives it. This module defines the vocabularies and the finite models with worlds and entities in which [`higher_order_logic.denotations`](denotations.qvr.md) evaluates terms. It declares one signature and five data types, and so it has no operations and no tests of its own.

## Vocabularies and models

A module that implements `Vocabulary` gives (i) the type of each constant, in the form of a signature of `lambda_calculus`; (ii) the type of entities; and (iii) the type of propositions. Below, $e$ and $t$ stand for the last two. The type checker establishes only that an implementation has these three operations at the declared types, and whether a model respects the types of the constants is decided by [`fits`](denotations.qvr.md#whether-a-denotation-fits-a-type) when a formula is evaluated.

A model `Finite(n, k, entries)` has $n$ worlds, numbered $0, \dots, n - 1$, a domain of entities $\{0, \dots, k - 1\}$, and a denotation for each constant it interprets. [`lookup`](denotations.qvr.md#denotations) reads the first entry with the name of a constant, and so a later entry with the same name has no effect. A denotation is one of the following.

- `Entity(e)` is an entity, which must satisfy $0 \le e < k$.
- `Proposition(xs)` is a proposition, given as the list of its truth values at the $n$ worlds.
- `Graph(rows)` is a function on entities, given by its graph, which lists its value at each entity in its domain.
- `Negate` is negation, `Connect(c)` is a binary connective (conjunction, disjunction, or implication), `Connected(c, xs)` is a binary connective applied to its first argument, and `Quantify(q)` is a quantifier (universal or existential) over the entities.
- `Couple(x, y)` is a pair, `Point` is the unit, and `Closure(env, body)` is the closure of a lambda term over the denotations of its free variables. Closures arise only in evaluation, and a model may not give one to a constant.

We write $[\![p]\!]_w$ for the truth value of a proposition $p$ at a world $w$, with $1$ for truth and $0$ for falsity. The logical operations act world by world:

$$
[\![\neg p]\!]_w = 1 - [\![p]\!]_w, \qquad [\![p \wedge q]\!]_w = \min([\![p]\!]_w, [\![q]\!]_w), \qquad
[\![\forall f]\!]_w = \min_{e < k} [\![f(e)]\!]_w,
$$

and likewise for disjunction, implication, and the existential quantifier, with material implication and with $\max$ in place of $\min$ for disjunction and the existential.

The quantifiers range over entities only, and so a model cannot give a constant the meaning of quantification over propositions or functions. With no entities, the universal quantifier returns the proposition that is true at every world and the existential the one that is true at none, as the empty minimum and maximum require.

`Problem` lists the reasons for which a term has no denotation or a formula no value. `IllTyped` wraps a typing problem of `lambda_calculus`, `Uninterpreted(name)` reports a constant to which the model gives no denotation, and `Mistyped(name)` reports a constant whose denotation does not fit its declared type.

The remaining constructors each record one mismatch between a denotation and the use made of it in evaluation. `OutsideDomain(e)` reports an entity that lies outside the domain or has no row in a graph, and `WrongLength(j)` reports a proposition with $j$ truth values where another number was required. `NotAFunction`, `NotAnEntity`, `NotAProposition`, and `NotAPair` report a denotation of another form in the position that their names give.

The block below declares the signature and these types.

```qvr
import std.data as D
import lambda_calculus as C

#! The constants and their types, the type of entities, and the type of
#! propositions.
export signature Vocabulary
    define constant_type(name : String) : D.Option[C.Lambda.Type] !{}
    define entity() : C.Lambda.Type !{}
    define proposition() : C.Lambda.Type !{}

#! The binary connectives a model may give a constant.
export family Connective : Type deriving (Eq, Show)
    constructor Conjunction : Connective
    constructor Disjunction : Connective
    constructor Implication : Connective

#! The quantifiers over the entities a model may give a constant.
export family Quantifier : Type deriving (Eq, Show)
    constructor Universal : Quantifier
    constructor Existential : Quantifier

#! What a term denotes in a model.
export family Denotation : Type deriving (Fold)
    constructor Entity : Int -> Denotation
    constructor Proposition : D.List[Bool] -> Denotation
    constructor Graph : D.List[Int * Denotation] -> Denotation
    constructor Negate : Denotation
    constructor Connect : Connective -> Denotation
    constructor Connected : Connective, D.List[Bool] -> Denotation
    constructor Quantify : Quantifier -> Denotation
    constructor Couple : Denotation, Denotation -> Denotation
    constructor Point : Denotation
    constructor Closure : D.List[Denotation], C.Lambda.Term -> Denotation

#! A model: the number of worlds, the number of entities, and the
#! denotations of the constants it interprets.
export family Frame : Type
    constructor Finite : Int, Int, D.List[String * Denotation] -> Frame

#! Why a formula has no value in a model.
export family Problem : Type
    constructor IllTyped : C.Problem -> Problem
    constructor Uninterpreted : String -> Problem
    constructor OutsideDomain : Int -> Problem
    constructor WrongLength : Int -> Problem
    constructor NotAFunction : Problem
    constructor NotAnEntity : Problem
    constructor NotAProposition : Problem
    constructor NotAPair : Problem
    constructor Mistyped : String -> Problem
```
