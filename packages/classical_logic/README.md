# Classical logic

A program that reasons classically needs to know whether a conclusion follows from some premises and what shows that it does or does not. `classical_logic` is a [QVR](https://quivers.dev/reference/qvr/) package for classical propositional logic and for first-order logic with equality. For propositional judgments it decides entailment by truth table and returns a countervaluation when there is one. For first-order judgments it evaluates formulas in finite structures provided by the caller, and it checks natural-deduction proofs in both languages.

The two semantic questions differ in what a finite computation can settle. A propositional judgment has finitely many valuations of its letters, so a search with a sufficient budget decides it. A first-order judgment quantifies over all structures, so evaluation in a finite class of finite structures can refute it with a countermodel but cannot establish it.

## Getting started

The package requires Quivers 0.100 or later with its `layers` extra, and it depends on the sibling package [`logic`](../logic/README.md). In a checkout of the workspace, set the `classical_logic` dependency of your project to the path of this directory and run `qvr lock`. Workspace release 0.1.0, described in the [workspace README](../../README.md), publishes version 0.1.0 of `classical_logic` under `quivers.dev`, and `qvr add logics/classical_logic` adds it.

A module then imports the root with `import classical_logic`, or one language with, for instance, `import classical_logic.propositional as P`. The [first worked example](src/classical_logic/examples/quantified_proofs.qvr.md) is a checked module that calls the first-order proof checker.

## Interface

The table below lists the public modules in manifest order with the role of each.

| Module | Role |
| --- | --- |
| [`classical_logic`](src/classical_logic.qvr.md) | Re-export the propositional and first-order modules as `Propositional` and `FirstOrder`. |
| [`classical_logic.connectives`](src/classical_logic/connectives.qvr.md) | Define the Boolean operations shared by propositional and first-order evaluation, with their equations checked in the two-element model. |
| [`classical_logic.propositional`](src/classical_logic/propositional.qvr.md) | Evaluate formulas, decide truth-table entailment within a budget, and infer the conclusions of natural-deduction proofs. |
| [`classical_logic.sequents`](src/classical_logic/sequents.qvr.md) | Prove or refute propositional sequents in the sequent calculus G3c, with certificates. |
| [`classical_logic.first_order`](src/classical_logic/first_order.qvr.md) | Evaluate terms and formulas with binding and equality in finite first-order structures. |
| [`classical_logic.first_order.proofs`](src/classical_logic/first_order/proofs.qvr.md) | Infer the conclusions of first-order natural deductions with equality by the deduction `ND` over the syntax `Proofs`, which extends `FirstOrder` with a sort for derivations, checking the eigenvariable conditions. |

The principal abstractions are a formula syntax for each language, a notion of model for each, and proofs. In the propositional module a model is a `Valuation`, and `search` takes premises, a conclusion and a budget of valuations. It returns `Valid` after examining the entire truth table, `Countervaluation(v)` at the first valuation that makes the premises true and the conclusion false, or `Incomplete` when the budget is spent, and it reports a negative budget as an error. The deduction `Derives` infers the formula a proof term proves: `conclusions` reads it from the deduction's closure, and `derives` checks a proof against premises and a conclusion. In the sequents module `prove` returns `Proved` with a certificate or `Refuted` for a sequent; since every premise of a rule of G3c has fewer connectives than its conclusion, the search ends without a budget of valuations.

In the first-order module a model is given by an implementation of the signature `Structure`, which the caller writes: a finite domain, a decision procedure for identity, and partial interpretations of the function and predicate symbols. The functor `Interpret` evaluates terms and formulas in such a structure and returns either a truth value or an `EvaluationProblem` that identifies an empty domain, an unbound variable, an undefined symbol or an element outside the domain. `infer` and `check` in the proofs module return `None` and false, respectively, for a derivation with an invalid step or an out-of-scope term.

Every exported function has the empty effect row. `BooleanModels` and `Interpret` implement `logic.models.Satisfaction`, and `ClosedProofs` implements `logic.judgments.Proofs`, so a client can pass them to the generic consequence and law-checking modules of `logic`. The client chooses the budget of a search, the structures and the class of structures over which consequence is taken, and the number of free term parameters of a first-order derivation.

The guarantees are of three kinds. The loader checks the equations of the Boolean connectives at every assignment of truth values. The tests check the search, the evaluators and the proof checkers on the judgments and derivations they list. The package does not prove soundness or completeness of either proof calculus for its semantics.

## Examples

- [Checking quantified proofs](src/classical_logic/examples/quantified_proofs.qvr.md) shows which quantifier and equality steps the first-order checker accepts and which it rejects. Each of its five tests passes on one accepted derivation and on at least one rejected variant, for instance a witness that is out of scope or an existential elimination whose conclusion mentions the fresh parameter.

## Checks

Run `qvr ci source --member classical_logic` at the workspace root to stage the sibling dependency and check this package. With a lockfile in this directory, `qvr test --no-cache src` runs the tests in the literate modules, which cover the truth-table search, the natural-deduction deduction, finite first-order evaluation and the first-order proof checker.

Run `python -m pytest -q checks` in this directory for the host check. It confirms that the loader checks the two-element model of the connectives and constructs its reduct, which it reads from the loader's theory layer. No check involves a numerical tolerance.

## Versions

The manifest identifies version 0.1.0, which requires Quivers 0.100 or later. See the [changelog](CHANGELOG.md) for changes and migration notes.

## License

The package is distributed under the MIT License, copyright Aaron Steven White. See [LICENSE](LICENSE).
