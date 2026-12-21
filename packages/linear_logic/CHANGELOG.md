# Changelog

The format follows [Keep a Changelog](https://keepachangelog.com/en/1.1.0/), and versions follow [Semantic Versioning](https://semver.org/spec/v2.0.0.html).

## [0.1.0] - Unreleased

### Added

- Add `linear_logic`, which defines the terms and formulas of MILL1 and the check that a formula's free variables are in scope.
- Add `linear_logic.first_order`, which defines a checker for natural deductions, a prover that searches for cut-free sequent proofs, and MILL1 as a logic.
- Add `linear_logic.lambek`, which translates Lambek formulas into MILL1 by string positions.
