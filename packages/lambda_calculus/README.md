# Lambda calculus

The simply typed lambda calculus is a small language of functions in which every term has a type. It is used to compose meanings from the meanings of parts, and it is also a logic: reading types as formulas, a term of a type is a proof of that formula.

`lambda_calculus` provides the calculus in [QVR](https://quivers.dev/reference/qvr/), with products and a unit type. It can check or infer the type of a term, reduce a term to its normal form, and search for a term of a given type, which amounts to searching for a proof. Terms may carry the types of their bound variables, as in Church's formulation, or omit them, as in Curry's, and the package translates between the two. Other packages use it as a target: [`substructural_logic`](https://github.com/quivers-dev/logics/tree/main/packages/substructural_logic) translates its proofs to lambda terms, and [`higher_order_logic`](https://github.com/quivers-dev/logics/tree/main/packages/higher_order_logic) evaluates lambda terms in models.

Each module is a [literate program](https://quivers.dev/reference/qvr/literate-modules/) whose examples `qvr test`
checks.

## Getting started

Use Quivers >=0.91 with its `layers` extra. In a local project, set the `lambda_calculus` dependency to the path of this package before running `qvr lock`. Import `lambda_calculus` in a QVR module. The [first worked example](src/lambda_calculus/examples/beta_reduction.qvr.md) contains a runnable QVR test.

## Interface

| Module | Provides | Mathematical content |
|---|---|---|
| [`lambda_calculus`](src/lambda_calculus.qvr.md) | everything below, and `Discipline`, `Logic`, `Church`, `Curry`, `Erase`, `Elaborate` | the calculus as intuitionistic logic of $\to$, $\times$, $\mathbf{1}$, with Church or Curry terms as proofs |
| [`lambda_calculus.syntax`](src/lambda_calculus/syntax.qvr.md) | `Lambda`, `Constants`, `NoConstants`, `erase`, `annotated`, `plain` | one syntax for annotated and bare binders; beta and projection rules as oriented equations |
| [`lambda_calculus.checking`](src/lambda_calculus/checking.qvr.md) | `Rejection`, `Checking`, `PureChecking` | typing of Church terms by structural recursion |
| [`lambda_calculus.unification`](src/lambda_calculus/unification.qvr.md) | `Variable`, `Inferred`, `Problem`, `Solution`, `unify`, `resolve` | most general unifiers with an occurs check and rigid type variables |
| [`lambda_calculus.generalization`](src/lambda_calculus/generalization.qvr.md) | `Naming`, `lower`, `annotate` | undetermined binder types named apart from the type variables in use |
| [`lambda_calculus.reduction`](src/lambda_calculus/reduction.qvr.md) | `Normalization`, `step`, `reduce`, `normal_form` | leftmost outermost reduction under a bound |
| [`lambda_calculus.typing`](src/lambda_calculus/typing.qvr.md) | `Inference`, `Typing`, `Pure` | principal types; elaboration; normalization of typable terms |
| [`lambda_calculus.inhabitation`](src/lambda_calculus/inhabitation.qvr.md) | `Search`, `inhabit` | inhabitation decided by uniform proof search |
| [`lambda_calculus.models`](src/lambda_calculus/models.qvr.md) | `Sizes`, `cardinality`, `satisfied` | set models, with no value for an unsized type |

### Add to a QVR project

Install Quivers with the `layers` extra using Python 3.14 or later, and run `qvr add` from the directory containing
your project's `qvr.toml`.

```sh
python -m pip install 'quivers[layers]>=0.90'
qvr add lambda_calculus
```

`Church` and `Curry` match the signatures of the [`logic`](https://github.com/quivers-dev/logics/tree/main/packages/logic) package, which states the laws they are tested
against.

[MIT license](LICENSE) · [References](README.md) · [Changelog](CHANGELOG.md)

## Examples

- [Reducing an identity application](src/lambda_calculus/examples/beta_reduction.qvr.md) The identity term returns its argument. The generated reduction substitutes the argument for the bound variable.

## Checks

Run `qvr ci source --member lambda_calculus` at the workspace root to stage dependencies and check this package. With a lockfile in this package, `qvr test --no-cache src` runs the literate checks.

## Versions

The manifest identifies version 0.1.0. See the [changelog](CHANGELOG.md) for changes and migration notes.

## License

[Package license](LICENSE).
