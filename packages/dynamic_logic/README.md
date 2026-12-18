# Dynamic logic

A pronoun can refer back to an indefinite in an earlier sentence, as in *A man walks in the park. He whistles.* In first-order logic, the quantifier that translates *a man* cannot bind a variable in the translation of the second sentence. Dynamic predicate logic ([Groenendijk and Stokhof, 1991](https://doi.org/10.1007/BF00628304)) accounts for such cases by letting a formula change the assignment of values to variables, so that a later formula can use a value that an earlier one introduced.

`dynamic_logic` provides dynamic predicate logic in [QVR](https://quivers.dev/reference/qvr/): its formulas, finite models in which they are interpreted, and its notion of entailment. Because the order of premises matters in this logic, entailment lacks several of the familiar structural properties. The package includes examples in which reflexivity, monotonicity, and transitivity each fail.

Each module is a [literate program](https://quivers.dev/reference/qvr/literate-modules/) whose examples `qvr test`
checks.

## Add to a QVR project

Install Quivers with the `layers` extra using Python 3.14 or later, and run `qvr add` from the directory containing
your project's `qvr.toml`.

```sh
python -m pip install 'quivers[layers]>=0.90'
qvr add dynamic_logic
```

## What the package provides

| Module | Provides | Mathematical content |
|---|---|---|
| [`dynamic_logic.semantics`](dynamic_logic/semantics.qvr.md) | `Formula`, `Structure`, `Assignment`, `Problem`, `interpreted`, `formula_eq`, `outputs`, `sequence` | the relation $[\![A]\!]$ between assignments |
| [`dynamic_logic`](dynamic_logic.qvr.md) | everything in `dynamic_logic.semantics`, and `DPL` | $A_1, \dots, A_n \vDash B$ iff every output of $[\![A_1]\!] ; \dots ; [\![A_n]\!]$ is an input of $[\![B]\!]$ |

`DPL` gives satisfaction and list contexts. Entailment over a chosen finite class of models is
`logic.Consequence(DPL, K)` from the [`logic`](https://github.com/quivers-dev/logics/tree/main/packages/logic) package.

[MIT license](LICENSE) · [References](REFERENCES.md) · [Changelog](CHANGELOG.md)
