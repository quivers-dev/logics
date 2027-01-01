# Changelog

The format follows [Keep a Changelog](https://keepachangelog.com/en/1.1.0/), and versions follow [Semantic Versioning](https://semver.org/spec/v2.0.0.html).

## [0.1.0] - 2027-01-01

### Added

- Add `linear_logic`, which defines the terms and formulas of MILL1 and the check that a formula's free variables are in scope.
- Add `linear_logic.first_order`, which re-exports `linear_logic.first_order.natural_deduction` and `linear_logic.first_order.prover`.
- Add `linear_logic.first_order.natural_deduction`, which defines the proof terms `Proof` and a deduction that checks them and infers their conclusions, with `infer` and `check`.
- Add `linear_logic.first_order.prover`, which defines the focused sequent calculus `Prover`, whose certificate search proves or refutes a judgment through `prove`, `proves`, and `decide`, and MILL1 as a logic.
- Add `linear_logic.lambek`, which translates Lambek formulas into MILL1 by string positions.
- Add the worked example `linear_logic.examples.hypothesis_uses`, which tests that the checker accepts a proof of the tensor of a formula with itself from two occurrences of that formula, each used once.

## Lineage

- Unreleased. Split, with the derivation pending and no record published. The syntax in `linear_logic`, the proof checker in `linear_logic.first_order` and the translation in `linear_logic.lambek` descend from `@quivers.dev/grammars/tlg` 0.3.0, the last release of `tlg` before the split, and `linear_logic` 0.1.0 is the first resulting release. `tlg` continues as a package, so the split is partial.
