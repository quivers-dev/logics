# Linear logic

`linear_logic` provides first-order multiplicative intuitionistic linear logic (MILL1) in [QVR](https://quivers.dev/reference/qvr/). Linear logic treats premises as resources, in that a proof must use each of them exactly once, and its first-order version can also state where a premise applies. If each word is a premise that mentions the string positions it spans, then a proof can combine two words only if their positions fit, which makes the logic useful for describing word order, including discontinuous constituents.

The package includes the formulas, a checker for natural deduction proofs, a prover that searches for a cut-free sequent proof of a conclusion from its premises, and the translation of the Lambek calculus into MILL1 due to [Moot and Piazza (2001)](https://doi.org/10.1023/A:1008399708659).

The fragment has the tensor, the linear implication and the two first-order quantifiers. The additive connectives, the exponentials, the units and classical linear logic are outside the package.

## Getting started

Use Quivers >=0.100 with its `layers` extra, on Python 3.14 or later. From a checkout, set the `linear_logic` dependency of your project to the path of this package before running `qvr lock`. The following commands install Quivers and add the package by name from the directory that contains your project's `qvr.toml`. Workspace release 0.1.0 publishes version 0.1.0 of `linear_logic` under `quivers.dev`.

```sh
python -m pip install 'quivers[layers]>=0.100'
qvr add logics/linear_logic
```

Import `linear_logic` in a QVR module for the formulas and `linear_logic.first_order` for the checker and the prover. The [first worked example](src/linear_logic/examples/hypothesis_uses.qvr.md) contains a runnable QVR test, and each module is a [literate program](https://quivers.dev/reference/qvr/literate-modules/) whose tests `qvr test` runs.

## Interface

A client provides formulas built from the constructors of `Logic`, and either a natural deduction to check or a judgment to decide. The following table lists the five public modules, the principal declarations each exports and the mathematical object each computes.

| Module | Provides | Mathematical content |
|---|---|---|
| [`linear_logic`](src/linear_logic.qvr.md) | `Logic`, `constant`, `span`, `scoped` | formulas $P(\vec t) \mid A \otimes B \mid A \multimap B \mid \forall x.\, A \mid \exists x.\, A$ over first-order terms |
| [`linear_logic.first_order`](src/linear_logic/first_order.qvr.md) | `Proof`, `infer`, `check`, `Prover`, `prove`, `proves`, `decide`, `MILL1` | natural deductions with eigenvariable conditions; cut-free sequent search with unification |
| [`linear_logic.first_order.natural_deduction`](src/linear_logic/first_order/natural_deduction.qvr.md) | `Proof`, `infer`, `check` | natural deductions with eigenvariable conditions, each hypothesis used exactly once |
| [`linear_logic.first_order.prover`](src/linear_logic/first_order/prover.qvr.md) | `Prover`, `prove`, `proves`, `decide`, `Decision`, `FormulaEquality`, `MILL1` | focused cut-free sequent search with unification; MILL1 as a logic |
| [`linear_logic.lambek`](src/linear_logic/lambek.qvr.md) | `Positions(F, P)`: `place`, `context_of`, `goal_of`, `ToMILL1` | $\lVert A/B\rVert^{l,r} = \forall x.\, \lVert B\rVert^{r,x} \multimap \lVert A\rVert^{l,x}$ and the other clauses, for any language of [`substructural_logic`](../substructural_logic/README.md) formulas |

Every operation is pure. `check` accepts a natural deduction only if it uses every hypothesis exactly once and meets the eigenvariable conditions, and `infer` returns `None` otherwise. `prove` returns a certificate of a sequent proof when search finds one, and `proves` holds when a certificate replays as a proof of the judgment it is offered for. `decide` returns `Provable`, `Unprovable`, `Undecided` when search stops at its item or work limit, or `Unscoped` for a judgment with a formula that is not closed. The translation refuses a named mode, a modality, the unit, an additive, and a bracketed antecedent, and it returns the reason.

The prover's module argues that the closure that `decide` searches is finite for every judgment, from two conditions that a static assertion checks at every rule, and `Undecided` reports a search that reached a limit before the closure was complete. That `Unprovable` means that no proof exists depends on the completeness of the rules of `Prover`, which restrict the order in which the rules of the cut-free calculus apply. The package assumes that completeness and does not prove it. `MILL1` matches the signatures of the [`logic`](../logic/README.md) package, and the translation is tested against `logic.translation.EntailmentLaws` on the judgments its module lists.

## Examples

- [Distinguishing two occurrences of a formula](src/linear_logic/examples/hypothesis_uses.qvr.md) checks that two occurrences of one formula count as two hypotheses. The test expects the checker to accept a proof of $a \otimes a$ from $a, a$ that uses each occurrence once.

## Checks

Run `qvr ci source --member linear_logic` at the workspace root to stage dependencies and check this package. With a lockfile in this package, `qvr test --no-cache src` runs the literate tests. They check the stated verdicts of the checker, the prover, and the translation on the proofs and judgments written in the modules. A property also compares the prover with a search that lacks its restrictions on every sequent with at most two hypotheses and at most two connectives and quantifiers, over atoms of one predicate. The tests support no claim about other judgments.

## Versions

The manifest identifies version 0.1.0, which requires Quivers >=0.100. See the [changelog](CHANGELOG.md) for changes and migration notes.

## License

The package is distributed under the MIT License, with the copyright notice of Aaron Steven White in the [package license](LICENSE).
