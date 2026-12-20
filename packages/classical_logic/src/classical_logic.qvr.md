---
title: Classical logic
description: Classical propositional logic and finite first-order semantics with equality.
---

The propositional module decides entailment by checking valuations and
interprets natural-deduction evidence through a native judgment. The first-order
module interprets terms and scoped formulas in a caller-provided structure.
[`classical_logic.first_order.proofs`](classical_logic/first_order/proofs.qvr.md)
checks natural deductions with quantifiers and equality.

```qvr
export import classical_logic.propositional as Propositional
export import classical_logic.first_order as FirstOrder
```
