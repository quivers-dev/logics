# Changelog

The format follows [Keep a Changelog](https://keepachangelog.com/en/1.1.0/), and versions follow [Semantic Versioning](https://semver.org/spec/v2.0.0.html).

## [0.1.0] - Unreleased

### Added

- Add `lambda_calculus`, the simply typed lambda calculus with products and a unit type, in one syntax for annotated and unannotated binders (`lambda_calculus.syntax`).
- Add a structural checker for annotated terms (`lambda_calculus.checking`).
- Add type inference with inference variables distinct from type variables (`lambda_calculus.unification`), principal types, and elaboration that names undetermined binder types apart (`lambda_calculus.generalization`, `lambda_calculus.typing`).
- Add bounded and typed normalization from the reduction rules stated as oriented equations (`lambda_calculus.reduction`).
- Add inhabitation decided by the contraction-free sequent calculus G4ip as a deduction over multiset contexts, with Church terms read from its certificates (`lambda_calculus.inhabitation`), and set models (`lambda_calculus.models`).
- Add the logics `Church` and `Curry`, with erasure and elaboration as proof translations between them.
