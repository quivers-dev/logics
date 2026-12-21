# Lambda calculus

The simply typed lambda calculus is a language of functions in which every term has a type. It is a standard medium for composing the meaning of an expression from the meanings of its parts, and it is also a logic: when types are read as formulas, a term of a type is a proof of that formula.

`lambda_calculus` implements the calculus in [QVR](https://quivers.dev/reference/qvr/) with arrow types, product types and a unit type. It checks or infers the type of a term, reduces a term to its normal form, and searches for a term of a given type, which amounts to searching for a proof in the intuitionistic logic of implication, conjunction and truth. Sum types and an empty type (disjunction and falsity), polymorphism and dependent types are outside the package.

Terms may carry the types of their bound variables, as in Church's formulation, or omit them, as in Curry's, and the package translates between the two. Other packages use it as a target: [`substructural_logic`](https://github.com/quivers-dev/logics/tree/main/packages/substructural_logic) translates its proofs to lambda terms, and [`higher_order_logic`](https://github.com/quivers-dev/logics/tree/main/packages/higher_order_logic) evaluates lambda terms in models.

Each module is a [literate program](https://quivers.dev/reference/qvr/literate-modules/) whose examples `qvr test` checks.

## Getting started

Use Quivers >=0.91 with its `layers` extra. To work from a checkout, set the `lambda_calculus` dependency of your project to the path of this package before running `qvr lock`, and import `lambda_calculus` in a QVR module. The [first worked example](src/lambda_calculus/examples/beta_reduction.qvr.md) is a runnable QVR test of a single beta reduction. To use a published release instead, see [Add to a QVR project](#add-to-a-qvr-project).

## Interface

The principal objects are the syntax `Lambda` of types and terms, the two logics `Church` and `Curry`, and the parameterized modules `Checking(Sig)` and `Typing(Sig)`. A client chooses the signature of constants `Sig`, and `PureChecking` and `Pure` are the two modules applied to the empty signature. A client also chooses between annotated and bare binders, and between the bounded normalizer `reduce` and the typed normalizer `Typing.normalize`.

Every operation is pure. Checking and inference return a reason when a term has no type (a `Rejection` or a `Problem`), bounded reduction returns `Unfinished` when its steps run out, and a set model returns no value for a type that it does not size. The unbounded `normal_form` does not return on a term without a normal form, and `Typing.normalize` calls it only after inference succeeds.

The tests check the stated properties on sample judgments and on generated terms. The package relies on three standard metatheorems that it does not prove: strong normalization of typable terms, principality of inferred types, and completeness of uniform proofs.

The table gives, for each public module, what it exports and the mathematical content of those exports.

| Module | Provides | Mathematical content |
|---|---|---|
| [`lambda_calculus`](src/lambda_calculus.qvr.md) | everything below, and `Discipline`, `TypeEquality`, `Logic`, `ChurchDiscipline`, `CurryDiscipline`, `Church`, `Curry`, `Erase`, `Elaborate` | the calculus as intuitionistic logic of $\to$, $\times$, $\mathbf{1}$, with Church or Curry terms as proofs |
| [`lambda_calculus.syntax`](src/lambda_calculus/syntax.qvr.md) | `Lambda`, `Constants`, `NoConstants`, `erase`, `annotated`, `plain` | one syntax for annotated and bare binders; beta and projection rules as oriented equations |
| [`lambda_calculus.checking`](src/lambda_calculus/checking.qvr.md) | `Rejection`, `Checking`, `PureChecking` | typing of Church terms by structural recursion |
| [`lambda_calculus.unification`](src/lambda_calculus/unification.qvr.md) | `Variable`, `Inferred`, `Problem`, `Solution`, `lift`, `same_variable`, `resolve`, `unify` | most general unifiers with an occurs check and rigid type variables |
| [`lambda_calculus.generalization`](src/lambda_calculus/generalization.qvr.md) | `Naming`, `type_names`, `context_names`, `term_names`, `rigid_names`, `lower`, `annotate` | undetermined binder types named apart from the type variables in use |
| [`lambda_calculus.reduction`](src/lambda_calculus/reduction.qvr.md) | `Normalization`, `step`, `reduce`, `normal_form` | leftmost outermost reduction under a bound |
| [`lambda_calculus.typing`](src/lambda_calculus/typing.qvr.md) | `Inference`, `Typing`, `Pure` | principal types; elaboration; normalization of typable terms |
| [`lambda_calculus.inhabitation`](src/lambda_calculus/inhabitation.qvr.md) | `Search`, `inhabit` | inhabitation decided by uniform proof search |
| [`lambda_calculus.models`](src/lambda_calculus/models.qvr.md) | `Sizes`, `cardinality`, `satisfied` | set models, with no value for an unsized type |

### Add to a QVR project

To use a published release, install Quivers with the `layers` extra using Python 3.14 or later, and run `qvr add` from the directory that contains your project's `qvr.toml`. The two commands below do this.

```sh
python -m pip install 'quivers[layers]>=0.90'
qvr add lambda_calculus
```

`Church` and `Curry` have the members that the signatures of the [`logic`](https://github.com/quivers-dev/logics/tree/main/packages/logic) package require, and `logic` states the laws against which they are tested.

[MIT license](LICENSE) · [References](README.md) · [Changelog](CHANGELOG.md)

## Examples

- [Reducing an identity application](src/lambda_calculus/examples/beta_reduction.qvr.md) asks whether the identity term returns its argument. The generated normalizer reduces $(\lambda x.\, x)\, \star$ to $\star$ by substituting the argument for the bound variable.

## Checks

Run `qvr ci source --member lambda_calculus` at the workspace root to stage the `logic` dependency and check this package. With a lockfile in this package directory, `qvr test --no-cache src` runs the tests and properties of every literate module. The properties use fixed seeds and 300 or 500 generated cases each. No check is numerical, so none has a tolerance.

## Versions

The manifest gives version 0.1.0, an initial development version that requires Quivers >=0.91. See the [changelog](CHANGELOG.md) for changes and migration notes.

## License

The package is distributed under the MIT License. See the [package license](LICENSE) for the copyright notice.
