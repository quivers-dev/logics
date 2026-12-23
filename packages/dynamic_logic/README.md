# Dynamic predicate logic

A pronoun can refer back to an indefinite in an earlier sentence, as in *A man walks in the park. He whistles.* In first-order logic, the quantifier that translates *a man* cannot bind a variable in the translation of the second sentence. Dynamic predicate logic ([Groenendijk and Stokhof, 1991](https://doi.org/10.1007/BF00628304)) accounts for such cases by interpreting a formula as a relation between assignments of values to variables, so that a later formula can read a value that an earlier existential quantifier introduced.

`dynamic_logic` implements dynamic predicate logic in [QVR](https://quivers.dev/reference/qvr/): its formulas, finite models in which they are interpreted, and dynamic entailment relative to a finite class of such models. Since the premises of a dynamic entailment are processed in order, the relation is not reflexive or transitive, and it is not monotone under premises added after the others. The root module checks one counterexample each to reflexivity, monotonicity and transitivity.

The package does not implement the propositional dynamic logic of programs, with its program iteration and tests, which is a different system (see the Stanford Encyclopedia of Philosophy entry on [propositional dynamic logic](https://plato.stanford.edu/entries/logic-dynamic/)). It also has no proof calculus and no decision procedure for entailment over all models.

## Getting started

Use Quivers >=0.95 with its `layers` extra, on Python 3.14 or later. From a checkout, set the `dynamic_logic` dependency of your project to the path of this package before running `qvr lock`. The following commands install Quivers and add the package by name from the directory that contains your project's `qvr.toml`, which requires that the package be available from the registry.

```sh
python -m pip install 'quivers[layers]>=0.95'
qvr add dynamic_logic
```

Import `dynamic_logic` in a QVR module. The [first worked example](src/dynamic_logic/examples/predicate_arity.qvr.md) contains a runnable QVR test, and each module is a [literate program](https://quivers.dev/reference/qvr/literate-modules/) whose tests `qvr test` runs.

## Interface

A client supplies formulas built from the constructors of the syntax `Dynamic`, with argument lists built from `NoVars` and `More`, one or more finite models built with `Domain`, and a class of models that implements `logic.ModelClass`. The following table lists the two public modules, the declarations each exports and the mathematical object each computes.

| Module | Provides | Mathematical content |
|---|---|---|
| [`dynamic_logic.semantics`](src/dynamic_logic/semantics.qvr.md) | `Dynamic`, `Formula`, `Vars`, `names`, `Structure`, `Assignment`, `Problem`, `formula_eq`, `interpreted`, `all_interpreted`, `outputs`, `continue_all`, `every_continues`, `variables`, `all_assignments`, `sequence`, `judgment_variables` | the relation $[\![A]\!]$ between assignments |
| [`dynamic_logic`](src/dynamic_logic.qvr.md) | everything in `dynamic_logic.semantics`, and `DPL` | $A_1, \dots, A_n \vDash B$ iff every output of $[\![A_1]\!] ; \dots ; [\![A_n]\!]$ is an input of $[\![B]\!]$ |

`DPL` gives satisfaction in one model and treats a context as a list of premises read in order. Entailment over a chosen finite class of models `K` is `logic.Consequence(DPL, K)` from the [`logic`](https://github.com/quivers-dev/logics/tree/main/packages/logic) package. All operations are pure. The operations `outputs`, `continue_all`, `every_continues` and `sequence` return a `D.Result`, whose error is the first `Problem` found in the model, the formula or an input. A formula that uses a predicate the model does not list, uses a listed predicate at the wrong arity, or uses a predicate for which the model lists a tuple with an entity outside the domain has no value in that model: `DPL.value` returns the `Problem`, and `DPL.satisfies` returns `logic.NoValue`.

A verdict that an entailment holds is relative to the chosen class. A model in the class that fails the judgment refutes the entailment in dynamic predicate logic, but satisfaction in every member of a finite class does not show that the entailment is valid.

## Examples

- [Comparing predicate applications](src/dynamic_logic/examples/predicate_arity.qvr.md) checks that formula equality compares argument lists as well as predicate names. The test expects an application of `p` to no arguments and an application of `p` to `x` to be unequal.

## Checks

Run `qvr ci source --member dynamic_logic` at the workspace root to stage dependencies and check this package. With a lockfile in this package, `qvr test --no-cache src` runs the literate tests. They check the stated verdicts for the formulas and the two-element models written in the modules, and they support no claim about other models.

## Versions

The manifest identifies version 0.1.0, which requires Quivers >=0.95. See the [changelog](CHANGELOG.md) for changes and migration notes.

## License

The package is distributed under the MIT License, copyright Aaron Steven White. See the [package license](LICENSE).
