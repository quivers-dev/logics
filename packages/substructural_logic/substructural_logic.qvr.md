---
title: "Substructural logics"
description: "The signature a language of formulas supplies, with a view of each formula's root connective, so sequent calculi stay generic."
---

A substructural logic restricts the structural rules of a sequent calculus. Without exchange the order of premises
matters, without weakening every premise must be used, and without contraction none may be used twice. The
nonassociative Lambek calculus $\mathbf{NL}$ of [Lambek (1961)](https://doi.org/10.1090/psapm/012/9972) gives up all
of them, including associativity, so that its antecedents are binary trees. The calculi of type-logical grammar add
structural rules back selectively, for some modes of combination and not others
([Moortgat, 1996](https://doi.org/10.1007/BF00159344)).

This package gives such calculi for any language of formulas that has the connectives they need. A language of
formulas supplies the signature `Formulas`: equality of formulas, modes and directions, and a *view* that says which
connective a formula has at its root. The calculus in [`substructural_logic.sequents`](substructural_logic/sequents.qvr.md)
reads formulas only through the view. [`substructural_logic.lambek`](substructural_logic/lambek.qvr.md) gives one
language of formulas and the logics $\mathbf{NL}$ and $\mathbf{L}$.

## The shape of a formula

A formula's shape is one of

$$
p \qquad \mathbf{1} \qquad A /_m B \qquad B \backslash_m A \qquad A \bullet_m B \qquad \Diamond_m A \qquad
\Box^{\downarrow}_m A \qquad A \wedge B \qquad A \vee B,
$$

an atom, the unit, a division of mode $m$ in either direction, a product of mode $m$, the two unary modalities of mode
$m$, and the additive conjunction and disjunction. `Residual(d, m, a, b)` is $a /_m b$ when $d$ is rightward and
$b \backslash_m a$ when $d$ is leftward: the result comes first and the argument second.

```qvr
import std.data as D

#! The connective at the root of a formula, with its immediate parts.
export family Shape[Fm : Type, Md : Type, Dr : Type] : Type
    constructor Atomic : Shape[Fm, Md, Dr]
    constructor Unit : Shape[Fm, Md, Dr]
    constructor Residual : Dr * Md * Fm * Fm -> Shape[Fm, Md, Dr]
    constructor Product : Md * Fm * Fm -> Shape[Fm, Md, Dr]
    constructor Diamond : Md * Fm -> Shape[Fm, Md, Dr]
    constructor Box : Md * Fm -> Shape[Fm, Md, Dr]
    constructor Meet : Fm * Fm -> Shape[Fm, Md, Dr]
    constructor Join : Fm * Fm -> Shape[Fm, Md, Dr]
```

## Languages of formulas

A language of formulas gives its formulas, modes and directions with an equality for each, the plain mode and the two
directions, the view, and a canonical form. `canonical(a)` returns the formula in the form the calculus compares, or
`None` if the language does not accept it as a formula.

```qvr
#! What the calculus needs to know about formulas.
export signature Formulas
    family Formula : Type
    family Mode : Type
    family Direction : Type
    define same_formula(a : Formula, b : Formula) : Bool !{}
    define same_mode(a : Mode, b : Mode) : Bool !{}
    define same_direction(a : Direction, b : Direction) : Bool !{}
    define plain() : Mode !{}
    define leftward() : Direction !{}
    define rightward() : Direction !{}
    define view(a : Formula) : Shape[Formula, Mode, Direction] !{}
    define canonical(a : Formula) : D.Option[Formula] !{}
```
