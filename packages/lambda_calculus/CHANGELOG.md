# Changelog

## 0.1.0

- Add `lambda_calculus`: the simply typed lambda calculus with products and a unit type, in one syntax for annotated and unannotated binders (`lambda_calculus.syntax`); a structural checker for annotated terms (`lambda_calculus.checking`); type inference with inference variables distinct from type variables (`lambda_calculus.unification`), principal types, and elaboration that names undetermined binder types apart (`lambda_calculus.generalization`, `lambda_calculus.typing`); bounded and typed normalization from the reduction rules stated as oriented equations (`lambda_calculus.reduction`); inhabitation by uniform proof search (`lambda_calculus.inhabitation`); set models (`lambda_calculus.models`); the logics `Church` and `Curry`; and erasure and elaboration as proof translations.
