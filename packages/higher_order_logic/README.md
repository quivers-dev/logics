# Higher-order logic

Semantic theories often represent the meaning of a sentence as a lambda term built from constants for words, connectives, and quantifiers. To ask whether the sentence is true in a situation, or whether one sentence entails another, such a term has to be evaluated in a model.

`higher_order_logic` provides this evaluation in [QVR](https://quivers.dev/reference/qvr/). A model has finitely many possible worlds and entities and says what each constant denotes, and a sentence denotes the set of worlds at which it is true. One sentence entails another in a model if the second is true at every world at which the first is. The user supplies the vocabulary of constants with their types, and the package checks that a term is well typed and that the model interprets its constants before it evaluates the term.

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
| [`higher_order_logic.denotations`](higher_order_logic/denotations.qvr.md) | `Vocabulary`, `Denotation`, `Frame`, `Problem`, `denote`, `apply`, `fits` | denotations of typed terms in finite intensional models |
| [`higher_order_logic`](higher_order_logic.qvr.md) | everything in `higher_order_logic.denotations`, and `TermEquality`, `Logic` | $M \vDash \Gamma \vdash A$ iff $\bigcap_{B \in \Gamma} [\![B]\!]_M \subseteq [\![A]\!]_M$, for formulas typed under the vocabulary |

Terms and their types come from [`lambda_calculus`](https://github.com/quivers-dev/logics/tree/main/packages/lambda_calculus). Entailment over a class of models is
`logic.Consequence` from the [`logic`](https://github.com/quivers-dev/logics/tree/main/packages/logic) package.

[MIT license](LICENSE) · [References](REFERENCES.md) · [Changelog](CHANGELOG.md)
