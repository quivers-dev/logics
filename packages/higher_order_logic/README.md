# Higher-order logic in finite models

Semantic theories often represent the meaning of a sentence as a simply typed lambda term built from constants for words, connectives and quantifiers. To ask whether the sentence is true in a situation, or whether one sentence entails another relative to a set of situations, such a term has to be evaluated in a model.

`higher_order_logic` implements this evaluation in [QVR](https://quivers.dev/reference/qvr/). A model has finitely many possible worlds and entities and gives a denotation to each constant it interprets, and a formula denotes the set of worlds at which it is true. A judgment is satisfied in a model when its conclusion is true at every world at which all of its premises are. The client supplies the vocabulary of constants with their types, and the package checks that a formula is well typed and that the model gives each of its constants a denotation of the declared type before it evaluates the formula.

The package evaluates formulas in given finite models. It is not a proof assistant: it has no proof terms, no proof checking and no proof search, and it does not decide validity over all models. The quantifiers that a model can assign to a constant range over entities only, so quantification over propositions or functions is not available.

## Getting started

Use Quivers >=0.91 with its `layers` extra, on Python 3.14 or later. From a checkout, set the `higher_order_logic` dependency of your project to the path of this package before running `qvr lock`. The following commands install Quivers and add the package by name from the directory that contains your project's `qvr.toml`, which requires that the package be available from the registry.

```sh
python -m pip install 'quivers[layers]>=0.91'
qvr add higher_order_logic
```

Import `higher_order_logic` in a QVR module. The [first worked example](src/higher_order_logic/examples/worldwise_conjunction.qvr.md) contains a runnable QVR test, and each module is a [literate program](https://quivers.dev/reference/qvr/literate-modules/) whose tests `qvr test` runs.

## Interface

A client makes three choices: (i) a module that implements `Vocabulary`, which gives the type of each constant and names the types of entities and propositions; (ii) one or more models built with `Finite`; and (iii) a class of models that implements `logic.ModelClass`. The following table lists the two public modules, the declarations each exports and the mathematical object each computes.

| Module | Provides | Mathematical content |
|---|---|---|
| [`higher_order_logic.models`](src/higher_order_logic/models.qvr.md) | `Vocabulary`, `Connective`, `Quantifier`, `Denotation`, `Frame`, `Problem` | vocabularies of typed constants and finite models with worlds and entities |
| [`higher_order_logic.denotations`](src/higher_order_logic/denotations.qvr.md) | everything in `higher_order_logic.models`, and `lookup`, `pointwise`, `worlds_of`, `proposition_of`, `denote`, `apply`, `fits` | denotations of typed terms in finite intensional models |
| [`higher_order_logic`](src/higher_order_logic.qvr.md) | everything in `higher_order_logic.denotations`, and `TermEquality`, `Logic` | $M \vDash \Gamma \vdash A$ iff $\bigcap_{B \in \Gamma} [\![B]\!]_M \subseteq [\![A]\!]_M$, for formulas typed under the vocabulary |

Terms and their types come from [`lambda_calculus`](https://github.com/quivers-dev/logics/tree/main/packages/lambda_calculus). `Logic(V)` gives satisfaction in one model, and entailment over a class of models is `logic.Consequence` from the [`logic`](https://github.com/quivers-dev/logics/tree/main/packages/logic) package. All operations are pure.

A formula has no value in a model when it does not have the type of propositions under the vocabulary, when the model does not interpret one of its constants, or when the model gives a constant a denotation that does not fit its declared type. In each case `Logic(V).value` returns a `Problem` that identifies the reason, and `Logic(V).satisfies` returns `logic.NoValue` for any judgment that contains such a formula.

## Examples

- [Conjunction across two possible worlds](src/higher_order_logic/examples/worldwise_conjunction.qvr.md) asks what `pointwise` returns for the conjunction of two propositions that are true at different worlds. The test expects a proposition that is false at both worlds.

## Checks

Run `qvr ci source --member higher_order_logic` at the workspace root to stage dependencies and check this package. With a lockfile in this package, `qvr test --no-cache src` runs the literate tests. They check the stated values and refusals for the formulas and models written in the modules, and they support no claim about other vocabularies or models.

## Versions

The manifest identifies version 0.1.0, which requires Quivers >=0.91. See the [changelog](CHANGELOG.md) for changes and migration notes.

## License

The package is distributed under the MIT License, with the copyright notice in the [package license](LICENSE).
