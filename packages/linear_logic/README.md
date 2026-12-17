# Linear logic

Linear logic treats premises as resources: a proof must use each of them exactly once. Its first-order version can also state where a premise applies. If each word is a premise that mentions the string positions it spans, then a proof can combine two words only if their positions fit, which makes the logic useful for describing word order, including discontinuous constituents.

`linear_logic` provides first-order multiplicative intuitionistic linear logic (MILL1) in [QVR](https://quivers.dev/reference/qvr/). It includes the formulas, a checker for natural deduction proofs, a prover that decides whether a conclusion follows from its premises, and the translation of the Lambek calculus into MILL1 due to [Moot and Piazza (2001)](https://doi.org/10.1023/A:1008399708659).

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
