# Lambda calculus

The simply typed lambda calculus is a small language of functions in which every term has a type. It is used to compose meanings from the meanings of parts, and it is also a logic: reading types as formulas, a term of a type is a proof of that formula.

`lambda_calculus` provides the calculus in [QVR](https://quivers.dev/reference/qvr/), with products and a unit type. It can check or infer the type of a term, reduce a term to its normal form, and search for a term of a given type, which amounts to searching for a proof. Terms may carry the types of their bound variables, as in Church's formulation, or omit them, as in Curry's, and the package translates between the two. Other packages use it as a target: [`substructural_logic`](https://github.com/quivers-dev/logics/tree/main/packages/substructural_logic) translates its proofs to lambda terms, and [`higher_order_logic`](https://github.com/quivers-dev/logics/tree/main/packages/higher_order_logic) evaluates lambda terms in models.

Each module is a [literate program](https://quivers.dev/reference/qvr/literate-modules/) whose examples `qvr test`
checks.

## Add to a QVR project

Install Quivers with the `layers` extra using Python 3.14 or later, and run `qvr add` from the directory containing
your project's `qvr.toml`.

```sh
python -m pip install 'quivers[layers]>=0.90'
qvr add lambda_calculus
```

## What the package provides

| Module | Provides | Mathematical content |
|---|---|---|
| [`lambda_calculus`](lambda_calculus.qvr.md) | `Lambda`, `Constants`, `Checking`, `Typing`, `step`, `reduce`, `inhabit`, `Sizes`, `Logic`, `Church`, `Curry`, `Erase`, `Elaborate` | typing of Church terms by structural recursion; inference by unification; normalization guarded by a bound or by typing; inhabitation as intuitionistic logic of $\to$, $\times$, $\mathbf{1}$; set models |

`Church` and `Curry` match the signatures of the [`logic`](https://github.com/quivers-dev/logics/tree/main/packages/logic) package, which states the laws they are tested
against.

[MIT license](LICENSE) · [References](REFERENCES.md) · [Changelog](CHANGELOG.md)
