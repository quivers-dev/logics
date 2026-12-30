---
title: "Substructural logics"
description: "The signature a language of formulas provides, with a view of each formula's root connective, so sequent calculi stay generic."
---

The rules of a sequent calculus can be written once and used with more than one syntax of categories if the calculus assumes little about its formulas. A substructural logic restricts the structural rules of a sequent calculus: without exchange the order of premises matters, without weakening every premise must be used, and without contraction no premise may be used twice. The nonassociative Lambek calculus $\mathbf{NL}$ of [Lambek (1961)](https://doi.org/10.1090/psapm/012/9972) gives up all three and associativity as well, so that its antecedents are binary trees. The multimodal calculi of type-logical grammar add structural rules back selectively, for some modes of combination and not for others ([Moortgat, 1996](https://doi.org/10.1007/BF00159344)).

The calculi of this package are stated for any language of formulas that has the connectives they need. Such a language implements the signature `Formulas` defined below, which asks for an equality on formulas, on modes and on directions, and for a *view* that returns the connective at the root of a formula together with its immediate parts. The rules in [`substructural_logic.sequents`](substructural_logic/sequents.qvr.md) read a formula only through its view, and [`substructural_logic.sequent_logics`](substructural_logic/sequent_logics.qvr.md) implements the signature for the multimodal Lambek formulas and gives the logics $\mathbf{NL}$ and $\mathbf{L}$ over them.

This module declares two types and has no tests of its own. The modules that implement or consume `Formulas` test the views they define.

## The shape of a formula

The shape of a formula is one of the following nine forms, which are an atom, the unit, a division of mode $m$ in either direction, a product of mode $m$, the two unary modalities of mode $m$, and the additive conjunction and disjunction.

$$
p \qquad \mathbf{1} \qquad A /_m B \qquad B \backslash_m A \qquad A \bullet_m B \qquad \Diamond_m A \qquad
\Box^{\downarrow}_m A \qquad A \wedge B \qquad A \vee B
$$

The family `Shape[Fm, Md, Dr]` below has one constructor for each form except that the two divisions share `Residual`, and it is parameterized by the types of formulas, modes and directions. `Residual(d, m, a, b)` is $a /_m b$ when $d$ is the rightward direction and $b \backslash_m a$ when $d$ is the leftward one. That is, the result always comes first and the argument second, whichever side the argument is sought on.

```qvr
import std.data as D

#! The connective at the root of a formula, with its immediate parts.
export family Shape[Fm : Type, Md : Type, Dr : Type] : Type
    constructor Atomic : Shape[Fm, Md, Dr]
    constructor Unit : Shape[Fm, Md, Dr]
    constructor Residual : Dr, Md, Fm, Fm -> Shape[Fm, Md, Dr]
    constructor Product : Md, Fm, Fm -> Shape[Fm, Md, Dr]
    constructor Diamond : Md, Fm -> Shape[Fm, Md, Dr]
    constructor Box : Md, Fm -> Shape[Fm, Md, Dr]
    constructor Meet : Fm, Fm -> Shape[Fm, Md, Dr]
    constructor Join : Fm, Fm -> Shape[Fm, Md, Dr]
```

## Languages of formulas

The signature `Formulas` below states what a language of formulas provides. It has three types (`Formula`, `Mode` and `Direction`), an equality on each, the plain mode, the two directions, the view, and a canonical form. `canonical(a)` returns the formula in the form in which the calculus compares it, or `None` if the language does not accept `a` as a formula. Every operation is pure.

The signature states no laws, and so the type checker establishes only that an implementation has these operations at these types. The rules of the calculus compare formulas, modes and directions through the three equalities alone. Their results thus mean what the rules say only if each equality is an equivalence relation and `view` returns equal shapes for equal formulas, which an implementation must ensure for itself.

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

## Package references

- Došen, K. (1992). A brief survey of frames for the Lambek calculus. *Mathematical Logic Quarterly*, 38(1), 179–187. [doi:10.1002/malq.19920380113](https://doi.org/10.1002/malq.19920380113)
  Cited in [`substructural_logic.lambek_logics`](substructural_logic/lambek_logics.qvr.md).
- Lambek, J. (1961). On the calculus of syntactic types. In *Structure of Language and its Mathematical Aspects*, Proceedings of Symposia in Applied Mathematics 12, 166–178. [doi:10.1090/psapm/012/9972](https://doi.org/10.1090/psapm/012/9972)
  Cited in [`substructural_logic`](substructural_logic.qvr.md) and [`substructural_logic.calculi`](substructural_logic/calculi.qvr.md).
- Moortgat, M. (1996). Multimodal linguistic inference. *Journal of Logic, Language and Information*, 5(3–4), 349–385. [doi:10.1007/BF00159344](https://doi.org/10.1007/BF00159344)
  Cited in [`substructural_logic`](substructural_logic.qvr.md) and [`substructural_logic.calculi`](substructural_logic/calculi.qvr.md).
- Pentus, M. (2006). Lambek calculus is NP-complete. *Theoretical Computer Science*, 357(1–3), 186–201. [doi:10.1016/j.tcs.2006.03.018](https://doi.org/10.1016/j.tcs.2006.03.018)
  Cited in [`substructural_logic.count`](substructural_logic/count.qvr.md).
- van Benthem, J. (1991). *Language in action: Categories, lambdas and dynamic logic*. North-Holland. [doi:10.1016/S0049-237X(09)X7024-2](https://doi.org/10.1016/S0049-237X%2809%29X7024-2)
  Cited in [`substructural_logic.count`](substructural_logic/count.qvr.md) and [`substructural_logic.curry_howard`](substructural_logic/curry_howard.qvr.md).
