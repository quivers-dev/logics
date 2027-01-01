# Higher-order logic in finite models

Semantic theories often represent the meaning of a sentence as a simply typed lambda term built from constants for words, connectives, and quantifiers. To ask whether the sentence is true in a situation, or whether one sentence entails another relative to a set of situations, such a term has to be evaluated in a model.

`higher_order_logic` implements this evaluation in [QVR](https://quivers.dev/reference/qvr/). A model has finitely many possible worlds and entities and gives a denotation to each constant it interprets, and a formula denotes the set of worlds at which it is true. A judgment is satisfied in a model when its conclusion is true at every world at which all of its premises are.

The client provides the vocabulary of constants with their types. Before it evaluates a formula, the package checks that the formula is well typed under that vocabulary and that the model gives each of its constants a denotation of the declared type.

The package evaluates formulas in the finite models that it is given. It has no proof terms, proof checking, or proof search, and it does not decide validity over all models, so it does not do the work of a proof assistant. The quantifiers that a model can assign to a constant range over entities only, and so quantification over propositions or functions is not available.

## Getting started

Use Quivers >=0.100 with its `layers` extra, on Python 3.14 or later. From a checkout, set the `higher_order_logic` dependency of the project to the path of this package before running `qvr lock`. The following commands install Quivers and add the package by name from the directory that contains the project's `qvr.toml`. Workspace release 0.1.0 publishes version 0.1.0 of `higher_order_logic` under `quivers.dev`.

```sh
python -m pip install 'quivers[layers]>=0.100'
qvr add logics/higher_order_logic
```

Import `higher_order_logic` in a QVR module to use the package. The [worked example](src/higher_order_logic/examples/worldwise_conjunction.qvr.md) contains a runnable QVR test, and each module is a [literate program](https://quivers.dev/reference/qvr/literate-modules/) whose tests `qvr test` runs.

## Interface

A client makes three choices: (i) a module that implements `Vocabulary`, which gives the type of each constant, the type of entities, and the type of propositions; (ii) one or more models built with `Finite`; and (iii) a class of models that implements `logic.ModelClass`. The following table lists the three public modules, the declarations each exports, and the mathematical object each computes.

| Module | Provides | Mathematical content |
|---|---|---|
| [`higher_order_logic.models`](src/higher_order_logic/models.qvr.md) | `Vocabulary`, `Connective`, `Quantifier`, `Denotation`, `Frame`, `Problem` | vocabularies of typed constants and finite models with worlds and entities |
| [`higher_order_logic.denotations`](src/higher_order_logic/denotations.qvr.md) | everything in `higher_order_logic.models`, and `lookup`, `pointwise`, `worlds_of`, `proposition_of`, `denote`, `apply`, `fits` | denotations of typed terms in finite intensional models |
| [`higher_order_logic`](src/higher_order_logic.qvr.md) | everything in `higher_order_logic.denotations`, and `TermEquality`, `Logic` | $M \vDash \Gamma \vdash A$ iff $\bigcap_{B \in \Gamma} [\![B]\!]_M \subseteq [\![A]\!]_M$, for formulas typed under the vocabulary |

Terms and their types come from [`lambda_calculus`](../lambda_calculus/README.md). `Logic(V)` gives satisfaction in one model, and entailment over a class of models is `logic.Consequence` from the [`logic`](../logic/README.md) package, applied to `Logic(V)` and the client's class. All operations are pure.

A formula has no value in a model when it does not have the type of propositions under the vocabulary, when the model does not interpret one of its constants, or when the model gives a constant a denotation that does not fit its declared type. In each case `Logic(V).value` returns a `Problem` that identifies the reason, and `Logic(V).satisfies` returns `logic.NoValue` for any judgment that contains such a formula.

Termination of evaluation depends on the same checks on types and denotations. Evaluation need not terminate on an ill-typed term or in a model that gives a constant a closure, and [`higher_order_logic.denotations`](src/higher_order_logic/denotations.qvr.md) gives the argument, which the package does not check mechanically, that it terminates once both checks pass.

## Examples

- [Conjunction across two possible worlds](src/higher_order_logic/examples/worldwise_conjunction.qvr.md) computes the conjunction of two propositions that are true at different worlds with `pointwise`. The test expects a proposition that is false at both worlds.

## Checks

Run `qvr ci source --member higher_order_logic` at the workspace root to stage dependencies and check this package. With a lockfile in this package, `qvr test --no-cache src` runs the literate tests. They check the stated values and refusals for the formulas and models written in the modules, and they support no claim about other vocabularies or models. In particular, no test checks the laws of a Boolean algebra for the world-by-world operations on propositions, and none applies a quantifier in a model without entities.

## Versions

The manifest identifies version 0.1.0, which requires Quivers >=0.100. See the [changelog](CHANGELOG.md) for changes and migration notes.

## License

The package is distributed under the MIT License, copyright Aaron Steven White. See the [package license](LICENSE).
