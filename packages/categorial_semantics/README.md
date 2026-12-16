# Categorial semantics

In a categorial grammar each rule of combination has a fixed semantic
counterpart, and each category a fixed semantic type. `categorial_semantics` gives
both for [QVR](https://quivers.dev/reference/qvr/) programs: the
combinators of application and composition as terms of
[`lambda_calculus`](https://github.com/quivers-dev/semantics/tree/main/packages/lambda_calculus),
their lifting to state-passing meanings with counts of the rules a
derivation used, a log-linear weighting of those counts, and the semantic
types of [`categorial`](https://github.com/quivers-dev/grammars/tree/main/packages/categorial)
categories as types of
[`lambda_calculus.typing`](https://github.com/quivers-dev/semantics/tree/main/packages/lambda_calculus).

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

| Module | Provides | Content |
|---|---|---|
| [`categorial_semantics`](categorial_semantics.qvr.md) | `forward_apply`, `backward_apply`, `forward_compose`, `backward_compose`, `raise`, `compose`, `compose_twice`, `combine` | combinators of categorial grammar; lifting to state-passing meanings |
| [`categorial_semantics.weights`](categorial_semantics/weights.qvr.md) | `rule_log_weight` | log-linear weights of rule counts |
| [`categorial_semantics.types`](categorial_semantics/types.qvr.md) | `semantic_type`, `sum_type` | the type map from categories to semantic types |
| [`categorial_semantics.interpretation`](categorial_semantics/interpretation.qvr.md) | `meanings` | interpret the categorial signs returned by a grammar as semantic terms |

[MIT license](LICENSE) · [References](REFERENCES.md) · [Changelog](CHANGELOG.md)
