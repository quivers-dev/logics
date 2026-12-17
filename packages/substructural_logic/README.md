# Substructural logic

A substructural logic drops some of the structural rules of classical sequent calculus: weakening, contraction,
exchange or association. `substructural_logic` gives, in [QVR](https://quivers.dev/reference/qvr/), sequent calculi in
which the antecedent is a tree and each structural rule is an option, generic in the language of formulas, with the
multimodal Lambek calculi as the main instance.

Each module is a [literate program](https://quivers.dev/reference/qvr/literate-modules/) whose examples `qvr test`
checks.

## Add to a QVR project

Install Quivers with the `layers` extra using Python 3.14 or later, and run `qvr add` from the directory containing
your project's `qvr.toml`.

```sh
python -m pip install 'quivers[layers]>=0.90'
qvr add substructural_logic
```

## What the package provides

| Module | Provides | Mathematical content |
|---|---|---|
| [`substructural_logic`](substructural_logic.qvr.md) | `Shape`, `Formulas` | the connectives $/, \backslash, \bullet, \Diamond, \Box^{\downarrow}, \mathbf{1}, \wedge, \vee$ as a view of any language of formulas |
| [`substructural_logic.sequents`](substructural_logic/sequents.qvr.md) | `Sequents(F)`: `Calculus`, `Structure`, `Sequent`, `steps`, `search`, `prove`, `check`, `diagnose` | cut-free sequent calculi over $\mathbf{NL}$ with structural laws and postulates; proof search; a certificate checker that does not use search |
| [`substructural_logic.lambek`](substructural_logic/lambek.qvr.md) | `Formula`, `Mode`, `LambekFormulas`, `Calc`, `Groupoid`, `Logic`, `NL`, `Lambek` | multimodal Lambek formulas; $\mathbf{NL}$ and $\mathbf{L}$ as logics; powerset residuated groupoid models |
| [`substructural_logic.count`](substructural_logic/count.qvr.md) | `Count(F)`: `count`, `order`, `balance`, `search` | count invariance $\sharp_p(\Gamma) = \sharp_p(A)$ and a search screened by it |
| [`substructural_logic.curry_howard`](substructural_logic/curry_howard.qvr.md) | `CurryHoward(F, A)`: `type_of`, `term`, `meaning`, `ToChurch`, `ToCurry` | certificates as typed lambda terms, a proof translation into [`lambda_calculus`](https://github.com/quivers-dev/logics/tree/main/packages/lambda_calculus) |

The logics match the signatures of the [`logic`](https://github.com/quivers-dev/logics/tree/main/packages/logic) package, which states the laws they are tested against.

[MIT license](LICENSE) · [References](REFERENCES.md) · [Changelog](CHANGELOG.md)
