---
title: "Translations between logics"
description: "Partial translations between logics that say why they refuse, with composition and checkers for whether entailment and proofs are preserved."
---

Two logics whose formulas and contexts differ can be compared through a translation. A translation maps the formulas and contexts of one logic to those of another. The Curry-Howard correspondence maps Lambek formulas to types, and the translation of [Moot and Piazza (2001)](https://doi.org/10.1023/A:1008399708659) maps them to formulas of first-order linear logic.

A translation need not be total. The simply typed lambda calculus has no sum types, for instance, so the Curry-Howard translation has no image for an additive disjunction. A translation is thus a partial map that returns a diagnostic when it refuses.

[`logic.translation.partial`](translation/partial.qvr.md) defines partial maps and their composition, the signatures of a translation and of a translation that also maps proofs, and the composites of translations. [`logic.translation.laws`](translation/laws.qvr.md) gives checkers for whether a translation preserves or reflects entailment and preserves proofs. This module re-exports both under the name `logic.translation`, and each exported name is explained in the module that defines it.

```qvr
export import logic.translation.partial
export import logic.translation.laws
```

## References

- Moot, R., & Piazza, M. (2001). Linguistic applications of first order intuitionistic linear logic. *Journal of Logic, Language and Information*, 10(2), 211–232. [doi:10.1023/A:1008399708659](https://doi.org/10.1023/A:1008399708659)
