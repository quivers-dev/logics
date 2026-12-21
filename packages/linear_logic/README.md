# Linear logic

`linear_logic` provides first-order multiplicative intuitionistic linear logic (MILL1) in [QVR](https://quivers.dev/reference/qvr/). Linear logic treats premises as resources, in that a proof must use each of them exactly once, and its first-order version can also state where a premise applies. If each word is a premise that mentions the string positions it spans, then a proof can combine two words only if their positions fit, which makes the logic useful for describing word order, including discontinuous constituents.

The package includes the formulas, a checker for natural deduction proofs, a prover that searches for a cut-free sequent proof of a conclusion from its premises, and the translation of the Lambek calculus into MILL1 due to [Moot and Piazza (2001)](https://doi.org/10.1023/A:1008399708659).

The fragment has the tensor, the linear implication and the two first-order quantifiers. The additive connectives, the exponentials, the units and classical linear logic are outside the package.

## Getting started

Use Quivers >=0.91 with its `layers` extra, on Python 3.14 or later. From a checkout, set the `linear_logic` dependency of your project to the path of this package before running `qvr lock`. The following commands install Quivers and add the package by name from the directory that contains your project's `qvr.toml`, which requires that the package be available from the registry.

```sh
python -m pip install 'quivers[layers]>=0.90'
qvr add linear_logic
```

Import `linear_logic` in a QVR module for the formulas and `linear_logic.first_order` for the checker and the prover. The [first worked example](src/linear_logic/examples/hypothesis_uses.qvr.md) contains a runnable QVR test, and each module is a [literate program](https://quivers.dev/reference/qvr/literate-modules/) whose tests `qvr test` runs.

## Interface

A client supplies formulas built from the constructors of `Logic`, and either a natural deduction to check or a judgment to decide. The following table lists the three public modules, the principal declarations each exports and the mathematical object each computes.

| Module | Provides | Mathematical content |
|---|---|---|
| [`linear_logic`](src/linear_logic.qvr.md) | `Logic`, `constant`, `span`, `scoped` | formulas $P(\vec t) \mid A \otimes B \mid A \multimap B \mid \forall x.\, A \mid \exists x.\, A$ over first-order terms |
| [`linear_logic.first_order`](src/linear_logic/first_order.qvr.md) | `Proof`, `infer`, `check`, `solve`, `decide`, `MILL1` | natural deductions with eigenvariable conditions; cut-free sequent search with unification |
| [`linear_logic.lambek`](src/linear_logic/lambek.qvr.md) | `Positions(F, P)`: `place`, `context_of`, `goal_of`, `ToMILL1` | $\lVert A/B\rVert^{l,r} = \forall x.\, \lVert B\rVert^{r,x} \multimap \lVert A\rVert^{l,x}$ and the other clauses, for any language of [`substructural_logic`](https://github.com/quivers-dev/logics/tree/main/packages/substructural_logic) formulas |

Every operation is pure. `check` accepts a natural deduction only if it uses every hypothesis exactly once and meets the eigenvariable conditions, and `infer` returns `None` otherwise. `decide` returns `Provable`, `Unprovable`, or `Unscoped` for a judgment with a formula that is not closed. The translation refuses a named mode, a modality, the unit, an additive and a bracketed antecedent, and it returns the reason.

The module argues that the search behind `decide` terminates on every judgment. That `Unprovable` means that no proof exists depends on the completeness of the cut-free calculus, which the package assumes and does not prove. `MILL1` matches the signatures of the [`logic`](https://github.com/quivers-dev/logics/tree/main/packages/logic) package, and the translation is tested against `logic.translation.EntailmentLaws` on the judgments its module lists.

## Examples

- [Distinguishing two occurrences of a formula](src/linear_logic/examples/hypothesis_uses.qvr.md) asks whether two occurrences of one formula count as two hypotheses. The test expects the checker to accept a proof of $a \otimes a$ from $a, a$ that uses each occurrence once.

## Checks

Run `qvr ci source --member linear_logic` at the workspace root to stage dependencies and check this package. With a lockfile in this package, `qvr test --no-cache src` runs the literate tests. They check the stated verdicts of the checker, the prover and the translation on the proofs and judgments written in the modules, and they support no claim about other judgments.

## Versions

The manifest identifies version 0.1.0, which requires Quivers >=0.91. See the [changelog](CHANGELOG.md) for changes and migration notes.

## License

The package is distributed under the MIT License, with the copyright notice of Julian Grove and Aaron Steven White in the [package license](LICENSE).
