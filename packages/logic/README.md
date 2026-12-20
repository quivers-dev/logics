# Logic

A logic says which conclusions follow from which premises, and it may back that up with proofs, with models, or with both. Logics differ in which of these they have. A proof system for grammar has a notion of proof and a search procedure, a logic of discourse may have models and no procedure for deciding entailment, and a three-valued logic can decide entailment by a truth table.

`logic` gives [QVR](https://quivers.dev/reference/qvr/) signatures for these parts, so that a program can be written for any logic that has the parts it needs. A logic built on the signatures can be tested against the structural laws of entailment, its proof search can be compared with its proof checker and its models, and a translation into another logic can be checked for whether it preserves or reflects entailment.

Use this package to define a logic or a translation between logics. To use an existing one, start from the packages listed [below](#related-packages).

Each module is a [literate program](https://quivers.dev/reference/qvr/literate-modules/) whose examples `qvr test`
checks.

## Getting started

Use Quivers >=0.91 with its `layers` extra. In a local project, set the `logic` dependency to the path of this package before running `qvr lock`. Import `logic` in a QVR module. The [first worked example](src/logic/examples/failure_priority.qvr.md) contains a runnable QVR test.

## Interface

| Module | Provides | Mathematical content |
|---|---|---|
| [`logic`](src/logic.qvr.md) | everything in `logic.judgments`, `logic.laws` and `logic.models` | the parts of a logic, checked together |
| [`logic.judgments`](src/logic/judgments.qvr.md) | `Language`, `Entailment`, `Verdicts`, `ClassifiedVerdicts`, `VerdictReaders`, `Decided`, `Contexts`, `Equality`, `ListContexts`, `Proofs`, `Search` | judgments $\Gamma \vdash A$ with verdicts that may be undecided; weakening and cut on list contexts |
| [`logic.laws`](src/logic/laws.qvr.md) | `Finding`, `keep`, `clean`, `failed`, `VerdictLaws`, `Laws` | reflexivity, monotonicity and transitivity as checkers that report counterexamples, undecided and refused instances |
| [`logic.models`](src/logic/models.qvr.md) | `Status`, `Models`, `Satisfaction`, `ModelClass`, `SoundSearch`, `Survey`, `Consequence`, `SearchLaws` | satisfaction with a third outcome for a judgment without value; consequence over a finite class of models; agreement, soundness and completeness as checkers |
| [`logic.translation`](src/logic/translation.qvr.md) | everything in `logic.translation.partial` and `logic.translation.laws` | translations between logics |
| [`logic.translation.partial`](src/logic/translation/partial.qvr.md) | `Partial`, `then`, `map_result`, `Failure`, `Translation`, `ProofTranslation`, `Compose`, `ComposeProofs` | partial maps with diagnostics and their composites |
| [`logic.translation.laws`](src/logic/translation/laws.qvr.md) | `EntailmentLaws`, `ProofLaws` | preservation and reflection of entailment; preservation of proofs |

### Add to a QVR project

Install Quivers with the `layers` extra using Python 3.14 or later, and run `qvr add` from the directory containing
your project's `qvr.toml`.

```sh
python -m pip install 'quivers[layers]>=0.90'
qvr add logic
```

A law checker returns `Holds` when no given instance is a counterexample. This is evidence about those instances and does not prove the law.

### Related packages

[`many_valued_logic`](https://github.com/quivers-dev/logics/tree/main/packages/many_valued_logic), [`dynamic_logic`](https://github.com/quivers-dev/logics/tree/main/packages/dynamic_logic),
[`lambda_calculus`](https://github.com/quivers-dev/logics/tree/main/packages/lambda_calculus), [`higher_order_logic`](https://github.com/quivers-dev/logics/tree/main/packages/higher_order_logic),
[`substructural_logic`](https://github.com/quivers-dev/logics/tree/main/packages/substructural_logic) and [`linear_logic`](https://github.com/quivers-dev/logics/tree/main/packages/linear_logic) are logics built on these
signatures.

[MIT license](LICENSE) · [References](README.md) · [Changelog](CHANGELOG.md)

## Examples

- [A failed law outranks an undecided instance](src/logic/examples/failure_priority.qvr.md) The earlier instance is undecided and the later one fails. The combined finding identifies the failure.

## Checks

Run `qvr ci source --member logic` at the workspace root to stage dependencies and check this package. With a lockfile in this package, `qvr test --no-cache src` runs the literate checks.

## Versions

The manifest identifies version 0.1.0. See the [changelog](CHANGELOG.md) for changes and migration notes.

## License

[Package license](LICENSE).
