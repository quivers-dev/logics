# Lambda calculus

The simply typed lambda calculus is both a programming language, whose terms reduce to normal forms, and a logic,
whose types are formulas and whose terms are proofs. `lambda_calculus` gives both readings in
[QVR](https://quivers.dev/reference/qvr/), with products and a unit type, for terms whose binders carry their types
(Church) or leave them out (Curry).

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
