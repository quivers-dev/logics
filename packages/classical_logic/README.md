# Classical Logic

Classical propositional entailment holds when every valuation that makes the premises true also makes the conclusion true. In first-order logic it holds when the conclusion is true in every structure that satisfies the premises. This difference determines what each module can check. A propositional search can exhaust the valuations of the letters in a formula, while a first-order calculation can evaluate a formula in a given finite structure and exhibit a countermodel when one is available.

[`classical_logic.propositional`](src/classical_logic/propositional.qvr.md) gives a truth-table search with a valuation budget, a countervaluation checker, and a native natural-deduction judgment. The judgment inspects a proof term and infers its conclusion. It is available through Quivers' judgment API. Search reports whether it found a countervaluation, examined the entire truth table, or exhausted its budget.

[`classical_logic.first_order`](src/classical_logic/first_order.qvr.md) gives scope-aware term and formula syntax, finite evaluation with equality, and a `Structure` signature for interpreting symbols. The `Interpret` functor implements the shared satisfaction interface from `logic.models`. A caller can reuse `logic.models.Consequence` to test an entailment relative to a class of finite structures.

Both modules use the operations in [`classical_logic.connectives`](src/classical_logic/connectives.qvr.md). Its finite model checks the Boolean equations, and a native view gives the disjunctive reduct.

[First-order proofs](src/classical_logic/first_order/proofs.qvr.md) check scoped natural deductions, including equality replacement and the conditions on fresh parameters.

## Getting started

Use Quivers >=0.92 with its `layers` extra. In a local project, set the `classical_logic` dependency to the path of this package before running `qvr lock`. Import `classical_logic` in a QVR module. The [first worked example](src/classical_logic/examples/quantified_proofs.qvr.md) contains a runnable QVR test.

## Interface

| Module | Role |
| --- | --- |
| [`classical_logic`](src/classical_logic.qvr.md) | Classical propositional logic and finite first-order semantics with equality. |
| [`classical_logic.connectives`](src/classical_logic/connectives.qvr.md) | The Boolean operations shared by classical propositional and first-order evaluation. |
| [`classical_logic.propositional`](src/classical_logic/propositional.qvr.md) | Evaluate formulas, decide finite truth-table entailment, and check natural-deduction proofs. |
| [`classical_logic.first_order`](src/classical_logic/first_order.qvr.md) | Interpret scoped terms and formulas over finite first-order structures. |
| [`classical_logic.first_order.proofs`](src/classical_logic/first_order/proofs.qvr.md) | Infer conclusions of first-order natural deductions with equality and checked eigenvariable conditions. |

## Examples

- [Checking quantified proofs](src/classical_logic/examples/quantified_proofs.qvr.md) Check universal and existential rules, equality substitution, and the scope of a witness.

## Checks

Run `qvr ci source --member classical_logic` at the workspace root to stage dependencies and check this package. With a lockfile in this package, `qvr test --no-cache src` runs the literate checks. Run `python -m pytest -q checks` in this package for the host checks.

## Versions

The manifest identifies version 0.1.0. See the [changelog](CHANGELOG.md) for changes and migration notes.

## License

[Package license](LICENSE).
