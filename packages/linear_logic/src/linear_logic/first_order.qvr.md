---
title: "Proofs in first-order linear logic"
description: "A checker for MILL1 natural deductions, covering term constraints and linearity, and a prover using cut-free sequent search with unification."
---

This module checks whether a given natural deduction proves its conclusion in MILL1 and searches for a proof of a given judgment. A proof in MILL1 must meet two independent conditions. The first is the set of constraints on terms, which quantifier instantiation and unification settle, and the second is linearity, the use of each hypothesis exactly once.

This module gives a checker for explicit natural deductions, which verifies both conditions, and a prover, which searches for a cut-free sequent proof. The two state their rules separately, in different calculi, and they share no code beyond the language of [`linear_logic`](../linear_logic.qvr.md). The tests compare them on the judgments listed in the section [The checker and the prover agree](first_order/prover.qvr.md#the-checker-and-the-prover-agree) of the prover's page.

The module has two parts.

1. [`linear_logic.first_order.natural_deduction`](first_order/natural_deduction.qvr.md) gives the proof terms `Proof` and the checker: `infer` returns the conclusion of a natural deduction that uses every hypothesis exactly once and meets the eigenvariable conditions, and `check` accepts a deduction for a stated conclusion.
2. [`linear_logic.first_order.prover`](first_order/prover.qvr.md) gives the deduction `Prover`, the functions `prove`, `proves`, and `decide`, and `MILL1` as a logic.

This module re-exports both, so that a client imports `linear_logic.first_order` for either, and the two re-exports are its only declarations.

```qvr
export import linear_logic.first_order.natural_deduction
export import linear_logic.first_order.prover
```
