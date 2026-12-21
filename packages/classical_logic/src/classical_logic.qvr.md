---
title: Classical logic
description: Classical propositional logic and finite first-order semantics with equality.
---

One import gives a client both languages of classical logic, which the root module re-exports. `Propositional` is [`classical_logic.propositional`](classical_logic/propositional.qvr.md), which decides entailment by enumerating valuations within a budget and infers the conclusion of a natural-deduction proof through a judgment. `FirstOrder` is [`classical_logic.first_order`](classical_logic/first_order.qvr.md), which evaluates terms and formulas with binding in a finite structure provided by the caller.

The other two public modules are not re-exported, and a client imports them by their own paths. [`classical_logic.connectives`](classical_logic/connectives.qvr.md) defines the Boolean operations that both evaluators use, and [`classical_logic.first_order.proofs`](classical_logic/first_order/proofs.qvr.md) checks natural deductions with quantifiers and equality. The fence below gives the two re-exports.

```qvr
export import classical_logic.propositional as Propositional
export import classical_logic.first_order as FirstOrder
```
