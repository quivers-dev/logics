# Changelog

The format follows [Keep a Changelog](https://keepachangelog.com/en/1.1.0/), and versions follow [Semantic Versioning](https://semver.org/spec/v2.0.0.html).

## [0.1.0] - 2027-01-01

### Added

- Add `classical_logic`, which re-exports `classical_logic.propositional` as `Propositional` and `classical_logic.first_order` as `FirstOrder`.
- Add `classical_logic.first_order.proofs`, which states classical first-order natural deduction with equality as a deduction over the derivations of `Proofs`, an extension of the syntax `FirstOrder`, infers their conclusions, and checks the eigenvariable conditions.
- Add `classical_logic.propositional`, with truth-table entailment within a budget of valuations, countervaluations, and the natural-deduction deduction `Derives`, whose proof terms mark an open assumption with `Assumed`.
- Add `classical_logic.sequents`, the sequent calculus G3c as a deduction whose sides are multisets of formulas, with proofs and refutations of sequents and checked certificates.
- Add `classical_logic.first_order`, with evaluation of formulas with binding and equality in finite structures that implement the signature `Structure` and a notation for formulas.
- Add `classical_logic.connectives`, whose Boolean operations are checked against their equations in the two-element model and whose disjunctive reduct is obtained through a view.
- Add the worked example `classical_logic.examples.quantified_proofs`, which tests the checker of `classical_logic.first_order.proofs` on the side conditions of the quantifier rules and of equality replacement, and on a proof of excluded middle for a quantified formula by reductio.
