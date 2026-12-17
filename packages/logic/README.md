# Logic

A logic says which conclusions follow from which premises, and it may back that up with proofs, with models, or with both. Logics differ in which of these they have. A proof system for grammar has a notion of proof and a search procedure, a logic of discourse may have models and no procedure for deciding entailment, and a three-valued logic can decide entailment by a truth table.

`logic` gives [QVR](https://quivers.dev/reference/qvr/) signatures for these parts, so that a program can be written for any logic that has the parts it needs. A logic built on the signatures can be tested against the structural laws of entailment, its proof search can be compared with its proof checker and its models, and a translation into another logic can be checked for whether it preserves or reflects entailment.

Use this package to define a logic or a translation between logics. To use an existing one, start from the packages listed [below](#related-packages).

Each module is a [literate program](https://quivers.dev/reference/qvr/literate-modules/) whose examples `qvr test`
checks.

## Add to a QVR project

Install Quivers with the `layers` extra using Python 3.14 or later, and run `qvr add` from the directory containing
your project's `qvr.toml`.

```sh
python -m pip install 'quivers[layers]>=0.90'
qvr add logic
```

## What the package provides

| Module | Provides | Mathematical content |
|---|---|---|
| [`logic`](logic.qvr.md) | `Language`, `Entailment`, `Verdicts`, `Contexts`, `Proofs`, `Search`, `Models`, `Satisfaction`, `ModelClass`, `Consequence`, `ListContexts`, `Finding`, `Laws`, `SearchLaws` | judgments $\Gamma \vdash A$ with verdicts that may be undecided; satisfaction with a third outcome for a judgment without value; consequence over a finite class of models; reflexivity, monotonicity, transitivity, soundness and completeness as checkers |
| [`logic.translation`](logic/translation.qvr.md) | `Partial`, `then`, `map_result`, `Translation`, `ProofTranslation`, `Compose`, `ComposeProofs`, `EntailmentLaws`, `ProofLaws` | partial maps with diagnostics; preservation and reflection of entailment; preservation of proofs |

A law checker returns `Holds` when no given instance is a counterexample. This is evidence about those instances and does not prove the law.

## Related packages

[`many_valued_logic`](https://github.com/quivers-dev/logics/tree/main/packages/many_valued_logic), [`dynamic_logic`](https://github.com/quivers-dev/logics/tree/main/packages/dynamic_logic),
[`lambda_calculus`](https://github.com/quivers-dev/logics/tree/main/packages/lambda_calculus), [`higher_order_logic`](https://github.com/quivers-dev/logics/tree/main/packages/higher_order_logic),
[`substructural_logic`](https://github.com/quivers-dev/logics/tree/main/packages/substructural_logic) and [`linear_logic`](https://github.com/quivers-dev/logics/tree/main/packages/linear_logic) are logics built on these
signatures.

[MIT license](LICENSE) · [References](REFERENCES.md) · [Changelog](CHANGELOG.md)
