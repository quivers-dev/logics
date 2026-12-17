# Categorial semantics

In a categorial grammar each rule of combination has a fixed semantic
counterpart, and each category a fixed semantic type. `categorial_semantics`
gives both for [QVR](https://quivers.dev/reference/qvr/) programs. It writes
the combinators of application and composition as terms of
[`lambda_calculus`](https://github.com/quivers-dev/semantics/tree/main/packages/lambda_calculus)
and maps the categories of
[`categorial`](https://github.com/quivers-dev/grammars/tree/main/packages/categorial)
to semantic types. It also lifts the combinators to meanings that pass a
state, counting the rules a derivation uses so that a log-linear model can
weight them.

Each module is a [literate
program](https://quivers.dev/reference/qvr/literate-modules/) whose examples
`qvr test` checks.

## Add to a QVR project

Install Quivers with the `layers` extra using Python 3.14 or later, and run
`qvr add` from the directory containing your project's `qvr.toml`.

```sh
python -m pip install 'quivers[layers]>=0.89'
qvr add categorial_semantics
```

## What the package provides

| Module | Provides | Mathematical content |
|---|---|---|
| [`categorial_semantics`](categorial_semantics.qvr.md) | `forward_apply`, `backward_apply`, `forward_compose`, `backward_compose`, `raise`, `compose`, `compose_twice`, `combine` | closed lambda terms for the rules of combination; lifting to state-passing meanings with rule counts |
| [`categorial_semantics.weights`](categorial_semantics/weights.qvr.md) | `rule_log_weight` | a log-linear model over derivations with rule counts as features |
| [`categorial_semantics.types`](categorial_semantics/types.qvr.md) | `semantic_type`, `sum_type` | the map from categories to types, and the types of the combinators |
| [`categorial_semantics.interpretation`](categorial_semantics/interpretation.qvr.md) | `meanings` | composition of a partial interpretation of proofs with the translation of lambda terms |

[MIT license](LICENSE) · [References](REFERENCES.md) · [Changelog](CHANGELOG.md)
