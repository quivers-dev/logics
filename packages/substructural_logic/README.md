# Substructural logic

In classical logic, premises can be reordered, reused, or ignored. Substructural logics restrict these operations, and the Lambek calculi restrict them to model grammar. If words are premises and their categories are formulas, a sentence is well formed when its category can be proved from the categories of its words, each used once and in order.

`substructural_logic` provides proof systems of this kind in [QVR](https://quivers.dev/reference/qvr/). The most restrictive one, the nonassociative Lambek calculus $\mathbf{NL}$, treats the premises as a binary tree. Reordering, regrouping, weakening, expansion, and contraction can each be added for a chosen mode of combination, and a postulate can add a structural rule that applies only to marked premises. The package searches for proofs, checks a recorded proof without using search, and translates a proof to a typed lambda term. The proof systems apply to any language of formulas that has the connectives they need, and a language of multimodal Lambek formulas is included.

The package has no cut rule and proves no metatheorem. Cut admissibility, soundness in the groupoid models, count invariance, and the completeness of proof search are stated in the modules with their arguments or sources, and the tests check each of them on the sequents and models they list.

## Getting started

Use Quivers >=0.100 with its `layers` extra, on Python 3.14 or later. From a checkout, set the `substructural_logic` dependency of your project to the path of this package before running `qvr lock`. The following commands install Quivers and add the package by name from the directory that contains your project's `qvr.toml`. Workspace release 0.1.0 publishes version 0.1.0 of `substructural_logic` under `quivers.dev`.

```sh
python -m pip install 'quivers[layers]>=0.100'
qvr add logics/substructural_logic
```

Import `substructural_logic.lambek_logics` in a QVR module to use the Lambek formulas and the logics over them. The [first worked example](src/substructural_logic/examples/lambek_equality.qvr.md) contains a runnable QVR test, and each module is a [literate program](https://quivers.dev/reference/qvr/literate-modules/) whose tests `qvr test` runs.

## Interface

A client chooses a calculus and a sequent. The calculi are the deductions of `substructural_logic.calculi` over the multimodal Lambek formulas, and a client declares a further calculus as a deduction that extends their rule signatures. `substructural_logic.sequents` states the calculi a second time for any language of formulas that implements the signature `Formulas`. There a calculus is `NL` extended by a list of laws with `With`, and `LambekFormulas` is the language provided.

The following table lists the twelve public modules, the principal declarations each exports, and the mathematical object each computes.

| Module | Provides | Mathematical content |
|---|---|---|
| [`substructural_logic`](src/substructural_logic.qvr.md) | `Shape`, `Formulas` | the connectives $/, \backslash, \bullet, \Diamond, \Box^{\downarrow}, \mathbf{1}, \wedge, \vee$ as a view of any language of formulas |
| [`substructural_logic.sequents`](src/substructural_logic/sequents.qvr.md) | everything in `substructural_logic.sequents.calculus` and `substructural_logic.sequents.search` | cut-free sequent calculi over $\mathbf{NL}$ with structural laws and postulates; proof search; a certificate checker that does not use search |
| [`substructural_logic.sequents.calculus`](src/substructural_logic/sequents/calculus.qvr.md) | `Sequents(F)`: `Calculus`, `Structure`, `Sequent`, `steps`, `check`, `diagnose` | the rules of the calculi over antecedent trees, and the certificate checker |
| [`substructural_logic.sequents.search`](src/substructural_logic/sequents/search.qvr.md) | `SequentSearch(F)`: `search`, `bounded_search`, `prove` | backward proof search as a deduction, with a contraction budget on each branch of a proof |
| [`substructural_logic.formulas`](src/substructural_logic/formulas.qvr.md) | `Formula`, `Mode`, `Direction` | the multimodal Lambek formulas, with modes and directions as data, in a module without deductions |
| [`substructural_logic.calculi`](src/substructural_logic/calculi.qvr.md) | `Formula`, `Mode`, `Core`, `NL`, `L`, `NLP`, `LP`, `NLDiamond`, `verdict` | the multimodal Lambek calculi as deductions: shared rule signatures, structural laws through views of the `algebra` theories, modes as facts |
| [`substructural_logic.lambek`](src/substructural_logic/lambek.qvr.md) | `Formula`, `Mode` | the rules of the calculi of `calculi` on contrasting sequents, certificates written by hand, and calculi declared from the rule signatures |
| [`substructural_logic.lambek_logics`](src/substructural_logic/lambek_logics.qvr.md) | `Groupoid`, `Logic`, `NL`, `Lambek` | $\mathbf{NL}$ and $\mathbf{L}$ as logics over the deductions of `calculi`; powerset residuated groupoid models |
| [`substructural_logic.sequent_logics`](src/substructural_logic/sequent_logics.qvr.md) | `LambekFormulas`, `Calc`, `Find`, `Logic`, `NL`, `Lambek` | $\mathbf{NL}$ and $\mathbf{L}$ as logics over the sequent calculi of `sequents` |
| [`substructural_logic.count`](src/substructural_logic/count.qvr.md) | `count`, `order`, `balance`, `screened` | count invariance $\sharp_p(\Gamma) = \sharp_p(A)$ for calculi whose rules and structural laws pass the `Conserving` check, and their search screened by it |
| [`substructural_logic.curry_howard`](src/substructural_logic/curry_howard.qvr.md) | `CurryHoward(F, A)`: `type_of`, `term`, `meaning`, `ToChurch`, `ToCurry` | certificates as typed lambda terms, a proof translation into [`lambda_calculus`](../lambda_calculus/README.md) |
| [`substructural_logic.algebra`](src/substructural_logic/algebra.qvr.md) | `NL`, `NLP`, `L`, `LP`, `Unital`, `MarkedExchange`, `MeetOrder`, `Residuated`, `Modal` | structural equations and adjunctions checked in finite models, including the product of subsets of a two-element groupoid |

Every operation is pure. For a deduction of `calculi`, `verdict` returns `Proved` when search returns a certificate that the deduction's checker accepts, `Refuted` when the closure of the question contains no proof, `Invalid` for a sequent outside the language of the calculus, `Incomplete` when search stops at its limits, or `Rejected` when the checker refuses the certificate.

In `sequents.search`, `search` returns `Proved` with a certificate, `Refuted` when it has exhausted the alternatives, `Incomplete` when the contraction budget or a chart limit cuts search short, or `Invalid` for a negative budget or a sequent the calculus does not admit. In `sequents.calculus`, `check` accepts or rejects a certificate, and `diagnose` returns the first node at which a rejected certificate fails, with the reason. The translation to lambda terms refuses a disjunction and an atom with no type, and the groupoid models give no value to a named mode, a modality, or the unit.

Only $\mathbf{NL}$ and $\mathbf{L}$ are exported as logics, by `lambek_logics` over the deductions and by `sequent_logics` over the sequent calculi. The names `NL`, `NLP`, `L`, and `LP` are equational theories of the structural operation in `substructural_logic.algebra` and deductions in `substructural_logic.calculi`. In `sequents`, a calculus with exchange is written with `With(Exchange(m), calc)`. The logics match the signatures of the [`logic`](../logic/README.md) package, which states the laws they are tested against.

## Examples

- [Comparing categories with reversed arguments](src/substructural_logic/examples/lambek_equality.qvr.md) checks that equality of Lambek formulas distinguishes the two divisions. The test expects $b \backslash a$ and $a / b$ to be unequal.

## Checks

Run `qvr ci source --member substructural_logic` at the workspace root to stage dependencies and check this package. With a lockfile in this package, `qvr test --no-cache src` runs the literate tests. They check the stated verdicts, certificates, terms, and model values for the sequents and finite models written in the modules, and they support no claim about other sequents.

Run `python -m pytest -q checks` in this package for the host checks. They load every module with the strict loader `quivers.dsl.load`, which checks the equations of each declared model at every assignment of its finite carrier. A load checks the module's whole import graph, so the checks load the modules that no other module imports and check that their graphs hold every module. They also require the loader and the test runner to refuse four false models: negated conjunction as a model of association, conjunction as the left residual of conjunction, the model `Two` with its two divisions swapped, and negated conjunction declared in a module that is only imported. A last check requires the loader to refuse a calculus that extends both `Conserving` and `Weakening`, at the rule `weaken_right`.

## Versions

The manifest identifies version 0.1.0, which requires Quivers >=0.100. See the [changelog](CHANGELOG.md) for changes and migration notes.

## License

The package is distributed under the MIT License, with the copyright notice of Aaron Steven White in the [package license](LICENSE).
