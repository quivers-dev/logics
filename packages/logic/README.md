# Logic

Logics differ in what a judgment's premises are, in what values formulas take, and in what a verdict on a judgment
says. `logic` states the parts a logic may have as separate [QVR](https://quivers.dev/reference/qvr/) signatures, so
that a logic supplies the parts it has and assumes nothing about the rest. It also states the structural laws of
entailment and the laws of translations once, as checkers that any logic or translation can run on itself.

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

A law checker returns `Holds` when no given instance is a counterexample. That is evidence on the instances, not a
proof of the law.

## Related packages

[`many_valued_logic`](https://github.com/quivers-dev/logics/tree/main/packages/many_valued_logic), [`dynamic_logic`](https://github.com/quivers-dev/logics/tree/main/packages/dynamic_logic),
[`lambda_calculus`](https://github.com/quivers-dev/logics/tree/main/packages/lambda_calculus), [`higher_order_logic`](https://github.com/quivers-dev/logics/tree/main/packages/higher_order_logic),
[`substructural_logic`](https://github.com/quivers-dev/logics/tree/main/packages/substructural_logic) and [`linear_logic`](https://github.com/quivers-dev/logics/tree/main/packages/linear_logic) are logics built on these
signatures.

[MIT license](LICENSE) · [References](REFERENCES.md) · [Changelog](CHANGELOG.md)
