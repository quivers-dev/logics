---
title: "Translations between logics"
description: "Partial translations between logics that say why they refuse, with composition and checkers for whether entailment and proofs are preserved."
---

A translation maps the formulas and contexts of one logic to those of another. Curry-Howard maps Lambek formulas to
types, and the translation of [Moot and Piazza (2001)](https://doi.org/10.1023/A:1008399708659) maps them to formulas
of first-order linear logic. A translation need not be total. The simply typed lambda calculus has no sum types, for
instance, so the Curry-Howard translation has no image for an additive disjunction. A translation is thus a partial
map that says why it refuses.

[`logic.translation.partial`](translation/partial.qvr.md) defines partial maps and their composition, the signatures
of a translation and of a translation that also carries proofs, and the composites of translations.
[`logic.translation.laws`](translation/laws.qvr.md) gives checkers for whether a translation preserves or reflects
entailment and preserves proofs. This module gathers both under the name `logic.translation`.

```qvr
export import logic.translation.partial
export import logic.translation.laws
```


