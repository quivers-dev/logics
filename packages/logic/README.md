# Logic

A logic says which conclusions follow from which premises, and it may support that with proofs, with models, or with both. Logics differ in which of these they have. A proof system for grammar has a notion of proof and a search procedure, a logic of discourse may have models and no procedure for deciding entailment, and a three-valued logic can decide entailment by a truth table.

`logic` gives [QVR](https://quivers.dev/reference/qvr/) signatures for these parts, so that a program can be written for any logic that has the parts the program uses. A logic built on the signatures can be tested against the structural laws of entailment on a list of its judgments, its proof search can be compared with its proof checker and with a list of its models, and a translation into another logic can be checked for whether it preserves or reflects entailment on the judgments given.

Use this package to define a logic or a translation between logics. To use an existing logic, start from the packages listed at the end of [Interface](#interface).

Each module is a [literate program](https://quivers.dev/reference/qvr/literate-modules/) whose tests and examples `qvr test` checks.

## Getting started

Use Quivers >=0.100 with its `layers` extra. In a local project, set the `logic` dependency to the path of this package before running `qvr lock`, and import `logic` in a QVR module. The [worked example](src/logic/examples/failure_priority.qvr.md) contains a runnable QVR test.

To use a published release instead, install Quivers with the `layers` extra using Python 3.14 or later, and run `qvr add` from the directory containing your project's `qvr.toml`. The commands below install the runtime and add this package.

```sh
python -m pip install 'quivers[layers]>=0.100'
qvr add logics/logic
```

## Interface

A logic implements the signatures for the parts it has, and a client chooses the instances on which each law is checked: the sample formulas, the judgments, the extra premises, and the models. Every operation is pure. A checker returns a `Finding`, which is `Holds` when no instance given is a counterexample, undecided, or refused, and which otherwise contains the first instance of the most severe kind.

A finding of `Holds` is evidence about the instances and models given. It does not prove the law, and the package proves no soundness or completeness theorem for any logic.

The table below lists each public module with its exports and the mathematical content it covers.

| Module | Provides | Mathematical content |
|---|---|---|
| [`logic`](src/logic.qvr.md) | everything in `logic.judgments`, `logic.laws`, and `logic.models` | the parts of a logic, checked together |
| [`logic.judgments`](src/logic/judgments.qvr.md) | `Language`, `Entailment`, `Verdicts`, `Decided`, `VerdictStatus`, `ClassifiedVerdicts`, `VerdictReaders`, `Contexts`, `Equality`, `ListContexts`, `Proofs`, `Search` | judgments $\Gamma \vdash A$ with verdicts that may be undecided; weakening and cut on list contexts |
| [`logic.laws`](src/logic/laws.qvr.md) | `Finding`, `keep`, `clean`, `failed`, `Laws` | reflexivity, monotonicity, and transitivity as checkers that report counterexamples, undecided instances, and refused instances |
| [`logic.models`](src/logic/models.qvr.md) | `Status`, `Models`, `Satisfaction`, `ModelClass`, `SoundSearch`, `Survey`, `Consequence`, `SearchLaws` | satisfaction with a third outcome for a judgment without value; consequence over a finite class of models; agreement, soundness, and completeness as checkers |
| [`logic.translation`](src/logic/translation.qvr.md) | everything in `logic.translation.partial` and `logic.translation.laws` | translations between logics |
| [`logic.translation.partial`](src/logic/translation/partial.qvr.md) | `Partial`, `then`, `map_result`, `Failure`, `Translation`, `ProofTranslation`, `Compose`, `ComposeProofs` | partial maps with diagnostics and their composites |
| [`logic.translation.laws`](src/logic/translation/laws.qvr.md) | `EntailmentLaws`, `ProofLaws` | preservation and reflection of entailment; preservation of proofs |

[`many_valued_logic`](../many_valued_logic/README.md), [`dynamic_logic`](../dynamic_logic/README.md), [`lambda_calculus`](../lambda_calculus/README.md), [`higher_order_logic`](../higher_order_logic/README.md), [`substructural_logic`](../substructural_logic/README.md), and [`linear_logic`](../linear_logic/README.md) are logics built on these signatures.

## Examples

- [A failed law outranks an undecided instance](src/logic/examples/failure_priority.qvr.md). When an undecided instance comes before a counterexample, the combined finding is the failure.

## Checks

Run `qvr ci source --member logic` at the workspace root to stage dependencies and check this package. With a lockfile in this package, `qvr test --no-cache src` runs the tests, properties, and examples of every literate module. The properties over lists and over findings run on generated inputs with fixed seeds, and the properties over a fixed set of names run at every assignment of those names. A passing run supports each law on the instances that the tests give, as described under [Interface](#interface), and none of the checks is numerical.

Run `python -m pytest -q checks` in this package for the host check. It gives the test runner that `qvr test` uses a module that reads one verdict as both holding and refuted, once ascribed to `Verdicts` and once passed to `Laws`. In both cases it requires the runner to refuse the module and to report the law `exclusive` with the verdict at which it fails.

## Versions

The manifest identifies version 0.1.0, which requires Quivers >=0.100. See the [changelog](CHANGELOG.md) for changes and migration notes.

## License

The package is distributed under the MIT License, copyright Aaron Steven White. See the [package license](LICENSE).
