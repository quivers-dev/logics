# Classical Logic

Classical propositional entailment holds when every valuation that makes the premises true also makes the conclusion true. In first-order logic it holds when the conclusion is true in every structure that satisfies the premises. This difference determines what each module can check. A propositional search can exhaust the valuations of the letters in a formula, while a first-order calculation can evaluate a formula in a given finite structure and exhibit a countermodel when one is available.

[`classical_logic.propositional`](classical_logic/propositional.qvr.md) gives a truth-table search with a valuation budget, a countervaluation checker, and a native natural-deduction judgment. The judgment inspects a proof term and infers its conclusion. It is available through Quivers' judgment API. Search reports whether it found a countervaluation, examined the entire truth table, or exhausted its budget.

[`classical_logic.first_order`](classical_logic/first_order.qvr.md) gives scope-aware term and formula syntax, finite evaluation with equality, and a `Structure` signature for interpreting symbols. The `Interpret` functor implements the shared satisfaction interface from `logic.models`. A caller can reuse `logic.models.Consequence` to test an entailment relative to a class of finite structures.

Both modules use the operations in [`classical_logic.connectives`](classical_logic/connectives.qvr.md). Its finite model checks the Boolean equations, and a native view gives the disjunctive reduct.

[First-order proof checking](classical_logic/first_order/proofs.qvr.md) checks natural deductions with equality, including the scope of witnesses. The [quantified proof examples](classical_logic/examples/quantified_proofs.qvr.md) cover acceptance and rejection.
