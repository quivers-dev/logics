---
title: "Sequent calculi with structured antecedents"
description: "A second statement of the cut-free calculi over NL, as proof search and an independent certificate checker over antecedent trees, for the modules that translate structures and certificates."
---

Given a sequent and a choice of structural rules, a client needs to know whether the sequent is derivable and whether a given derivation establishes it. The calculi of this package are the deductions of [`substructural_logic.calculi`](calculi.qvr.md). This module states cut-free sequent calculi a second time, as a search and a checker written over antecedent trees, for the modules that translate its structures and certificates: [`substructural_logic.curry_howard`](curry_howard.qvr.md) and `linear_logic.lambek`. It is generic in the language of formulas, which is any implementation of `Formulas` over the connectives of [`substructural_logic`](../substructural_logic.qvr.md), and it alone states contraction, which its search bounds by a budget on each branch of a proof. An antecedent is a tree, which is the empty structure, a hypothesis, a fork of mode $m$ or a bracket of mode $m$:

$$
\Gamma, \Delta ::= \epsilon \mid A \mid (\Gamma \circ_m \Delta) \mid \langle \Gamma \rangle^m.
$$

A sequent $\Gamma \vdash A$ is written `Entails(x, a)`. A *calculus* is $\mathbf{NL}$ together with a list of laws, each of which admits further modes or connectives, adds a structural rule, or (in one case) excludes the product. Every rule reads a formula only through its view, and compares formulas, modes and directions only through the equalities of the language.

The rules appear twice in the code, once as the function `steps`, which generates the rule instances that end in a given sequent, and once as the predicate `licensed`, which decides whether a recorded instance is one. Proof search uses the first and the certificate checker uses the second. The checker never calls `steps` or the rewriting functions behind it, and it shares with search only the data types and the operations on structures and patterns (`plug`, `combine`, `extend` and `capture`). This module has no tests of its own. [`substructural_logic.sequent_logics`](sequent_logics.qvr.md) tests search against the checker on the judgments it lists, and [`substructural_logic.lambek`](lambek.qvr.md) tests contraction within a budget.

The module has two parts, each a functor that is generic in the language of formulas.

1. [`substructural_logic.sequents.calculus`](sequents/calculus.qvr.md) gives `Sequents(F)`, with the structures, the sequents, the calculi and their laws, the rules, the certificates, and the checker.
2. [`substructural_logic.sequents.search`](sequents/search.qvr.md) gives `SequentSearch(F)`, with `search`, `bounded_search`, and `prove`.

This module re-exports both, and the two re-exports are its only declarations.

```qvr
export import substructural_logic.sequents.calculus
export import substructural_logic.sequents.search
```
