# Changelog

The format follows [Keep a Changelog](https://keepachangelog.com/en/1.1.0/), and versions follow [Semantic Versioning](https://semver.org/spec/v2.0.0.html).

## [0.1.0] - 2027-01-01

### Added

- Add `lambda_calculus`, the simply typed lambda calculus with products and a unit type, in one syntax for annotated and unannotated binders (`lambda_calculus.syntax`).
- Add a structural checker for annotated terms (`lambda_calculus.checking`).
- Add `lambda_calculus.typing`, which states type inference for annotated and unannotated binders as the judgment `Elaborates` over the syntax `Typed`, at a given type or at the principal type. Its `Typing(Sig)` gives `principal`, `has_type`, `elaborate`, and `normalize` over the constants of `Sig`, with undetermined binder types named apart from the type variables in use, and `Pure` is `Typing(NoConstants)`.
- Add `Problem` to `lambda_calculus.typing`, the reason that a term has no type or not the type asked for. `Clash` and `Cyclic` carry the two terms of `Elaborates.Open` on which unification failed, `OtherFailure` keeps any other failure of the judgment, and an application whose function has no arrow type is refused with `Clash` before its argument is typed.
- Add bounded and typed normalization from the reduction rules stated as oriented equations (`lambda_calculus.reduction`).
- Add inhabitation decided by the contraction-free sequent calculus G4ip as a deduction over multiset contexts, with Church terms read from its certificates (`lambda_calculus.inhabitation`), and set models (`lambda_calculus.models`).
- Add the logics `Church` and `Curry`, with erasure and elaboration as proof translations between them.
- Add the worked example `lambda_calculus.examples.beta_reduction`, which tests that the generated normalizer reduces the identity applied to the unit element to the unit element.
