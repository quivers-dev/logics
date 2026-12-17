# Higher-order logic

In higher-order logic a formula is a typed lambda term of the type of propositions. `higher_order_logic` evaluates
such formulas in finite intensional models in [QVR](https://quivers.dev/reference/qvr/): a model has finitely many
worlds and entities, and a formula denotes the set of worlds where it is true.

Each module is a [literate program](https://quivers.dev/reference/qvr/literate-modules/) whose examples `qvr test`
checks.

## Add to a QVR project

Install Quivers with the `layers` extra using Python 3.14 or later, and run `qvr add` from the directory containing
your project's `qvr.toml`.

```sh
python -m pip install 'quivers[layers]>=0.90'
qvr add higher_order_logic
```

## What the package provides

| Module | Provides | Mathematical content |
|---|---|---|
| [`higher_order_logic`](higher_order_logic.qvr.md) | `Vocabulary`, `Denotation`, `Frame`, `Problem`, `denote`, `apply`, `Logic` | $M \vDash \Gamma \vdash A$ iff $\bigcap_{B \in \Gamma} [\![B]\!]_M \subseteq [\![A]\!]_M$, for formulas typed under the vocabulary |

Terms and their types come from [`lambda_calculus`](https://github.com/quivers-dev/logics/tree/main/packages/lambda_calculus). Entailment over a class of models is
`logic.Consequence` from the [`logic`](https://github.com/quivers-dev/logics/tree/main/packages/logic) package.

[MIT license](LICENSE) · [References](REFERENCES.md) · [Changelog](CHANGELOG.md)
