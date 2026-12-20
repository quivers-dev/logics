---
title: Classical logic
description: Classical propositional logic and finite first-order semantics with equality.
---

The propositional module decides entailment by checking valuations and interprets natural-deduction evidence through a native judgment. The first-order module interprets terms and scoped formulas over a structure supplied by the caller.

```qvr
export import classical_logic.propositional as Propositional
export import classical_logic.first_order as FirstOrder
```
