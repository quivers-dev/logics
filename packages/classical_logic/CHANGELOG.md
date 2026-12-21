# Changelog

The format follows [Keep a Changelog](https://keepachangelog.com/en/1.1.0/), and versions follow [Semantic Versioning](https://semver.org/spec/v2.0.0.html).

## [0.1.0] - Unreleased

### Added

- Add `classical_logic.first_order.proofs`, which infers the conclusions of classical first-order natural deductions with equality and checks the eigenvariable conditions.
- Add `classical_logic.propositional`, with truth-table entailment within a budget of valuations, countervaluations, and the natural-deduction judgment `Derives`.
- Add `classical_logic.first_order`, with evaluation of formulas with binding and equality in finite structures that implement the signature `Structure`.
- Add `classical_logic.connectives`, whose Boolean operations are checked against their equations in the two-element model and whose disjunctive reduct is obtained through a view.
