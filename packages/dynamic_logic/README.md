# Dynamic logic

In dynamic predicate logic a formula denotes a relation between assignments, so that an existential quantifier in one
sentence can bind a pronoun in the next. `dynamic_logic` provides its formulas, finite models and entailment in
[QVR](https://quivers.dev/reference/qvr/), and shows that this entailment is neither reflexive, monotone nor
transitive.

Each module is a [literate program](https://quivers.dev/reference/qvr/literate-modules/) whose examples `qvr test`
checks.

## Add to a QVR project

Install Quivers with the `layers` extra using Python 3.14 or later, and run `qvr add` from the directory containing
your project's `qvr.toml`.

```sh
python -m pip install 'quivers[layers]>=0.90'
qvr add dynamic_logic
```

## What the package provides

| Module | Provides | Mathematical content |
|---|---|---|
| [`dynamic_logic`](dynamic_logic.qvr.md) | `Formula`, `Structure`, `Assignment`, `Problem`, `DPL`, `interpreted`, `formula_eq` | the relation $[\![A]\!]$ between assignments; $A_1, \dots, A_n \vDash B$ iff every output of $[\![A_1]\!] ; \dots ; [\![A_n]\!]$ is an input of $[\![B]\!]$ |

`DPL` gives satisfaction and list contexts. Entailment over a chosen finite class of models is
`logic.Consequence(DPL, K)` from the [`logic`](https://github.com/quivers-dev/logics/tree/main/packages/logic) package.

[MIT license](LICENSE) · [References](REFERENCES.md) · [Changelog](CHANGELOG.md)
