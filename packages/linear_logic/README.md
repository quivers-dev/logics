# Linear logic

In linear logic each hypothesis of a proof is used exactly once. `linear_logic` gives first-order multiplicative
intuitionistic linear logic (MILL1) in [QVR](https://quivers.dev/reference/qvr/): its formulas, a checker for natural
deductions, a prover that decides provability, and the translation of Lambek formulas into MILL1, in which word order
becomes a matter of string positions.

Each module is a [literate program](https://quivers.dev/reference/qvr/literate-modules/) whose examples `qvr test`
checks.

## Add to a QVR project

Install Quivers with the `layers` extra using Python 3.14 or later, and run `qvr add` from the directory containing
your project's `qvr.toml`.

```sh
python -m pip install 'quivers[layers]>=0.90'
qvr add linear_logic
```

## What the package provides

| Module | Provides | Mathematical content |
|---|---|---|
| [`linear_logic`](linear_logic.qvr.md) | `Logic`, `constant`, `span`, `scoped` | formulas $P(\vec t) \mid A \otimes B \mid A \multimap B \mid \forall x.\, A \mid \exists x.\, A$ over first-order terms |
| [`linear_logic.first_order`](linear_logic/first_order.qvr.md) | `Proof`, `infer`, `check`, `solve`, `decide`, `MILL1` | natural deductions with eigenvariable conditions; cut-free sequent search with unification, a decision procedure |
| [`linear_logic.lambek`](linear_logic/lambek.qvr.md) | `Positions(F, P)`: `place`, `context_of`, `goal_of`, `ToMILL1` | $\lVert A/B\rVert^{l,r} = \forall x.\, \lVert B\rVert^{r,x} \multimap \lVert A\rVert^{l,x}$ and the other clauses, for any language of [`substructural_logic`](https://github.com/quivers-dev/logics/tree/main/packages/substructural_logic) formulas |

`MILL1` matches the signatures of the [`logic`](https://github.com/quivers-dev/logics/tree/main/packages/logic) package, and the translation is tested against
`logic.translation.EntailmentLaws`.

[MIT license](LICENSE) · [References](REFERENCES.md) · [Changelog](CHANGELOG.md)
