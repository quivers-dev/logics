# Linear logic

Linear logic treats premises as resources: a proof must use each of them exactly once. Its first-order version can also state where a premise applies. If each word is a premise that mentions the string positions it spans, then a proof can combine two words only if their positions fit, which makes the logic useful for describing word order, including discontinuous constituents.

`linear_logic` provides first-order multiplicative intuitionistic linear logic (MILL1) in [QVR](https://quivers.dev/reference/qvr/). It includes the formulas, a checker for natural deduction proofs, a prover that decides whether a conclusion follows from its premises, and the translation of the Lambek calculus into MILL1 due to [Moot and Piazza (2001)](https://doi.org/10.1023/A:1008399708659).

Each module is a [literate program](https://quivers.dev/reference/qvr/literate-modules/) whose examples `qvr test`
checks.

## Getting started

Use Quivers >=0.91 with its `layers` extra. In a local project, set the `linear_logic` dependency to the path of this package before running `qvr lock`. Import `linear_logic` in a QVR module. The [first worked example](src/linear_logic/examples/hypothesis_uses.qvr.md) contains a runnable QVR test.

## Interface

| Module | Provides | Mathematical content |
|---|---|---|
| [`linear_logic`](src/linear_logic.qvr.md) | `Logic`, `constant`, `span`, `scoped` | formulas $P(\vec t) \mid A \otimes B \mid A \multimap B \mid \forall x.\, A \mid \exists x.\, A$ over first-order terms |
| [`linear_logic.first_order`](src/linear_logic/first_order.qvr.md) | `Proof`, `infer`, `check`, `solve`, `decide`, `MILL1` | natural deductions with eigenvariable conditions; cut-free sequent search with unification, a decision procedure |
| [`linear_logic.lambek`](src/linear_logic/lambek.qvr.md) | `Positions(F, P)`: `place`, `context_of`, `goal_of`, `ToMILL1` | $\lVert A/B\rVert^{l,r} = \forall x.\, \lVert B\rVert^{r,x} \multimap \lVert A\rVert^{l,x}$ and the other clauses, for any language of [`substructural_logic`](https://github.com/quivers-dev/logics/tree/main/packages/substructural_logic) formulas |

### Add to a QVR project

Install Quivers with the `layers` extra using Python 3.14 or later, and run `qvr add` from the directory containing
your project's `qvr.toml`.

```sh
python -m pip install 'quivers[layers]>=0.90'
qvr add linear_logic
```

`MILL1` matches the signatures of the [`logic`](https://github.com/quivers-dev/logics/tree/main/packages/logic) package, and the translation is tested against
`logic.translation.EntailmentLaws`.

[MIT license](LICENSE) · [References](README.md) · [Changelog](CHANGELOG.md)

## Examples

- [Distinguishing two occurrences of a formula](src/linear_logic/examples/hypothesis_uses.qvr.md) A tensor proof needs two uses. Two occurrences of the same formula suffice when the proof names them separately.

## Checks

Run `qvr ci source --member linear_logic` at the workspace root to stage dependencies and check this package. With a lockfile in this package, `qvr test --no-cache src` runs the literate checks.

## Versions

The manifest identifies version 0.1.0. See the [changelog](CHANGELOG.md) for changes and migration notes.

## License

[Package license](LICENSE).
