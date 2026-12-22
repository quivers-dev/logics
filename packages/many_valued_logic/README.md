# Many-valued logic

In classical logic every sentence is true or false. Many-valued logics add further truth values, for instance one for sentences that are undefined because a presupposition fails, or one for borderline cases of a vague predicate. Such a logic must say how the connectives treat the added values, and which values the premises and the conclusion of a valid argument may take.

`many_valued_logic` implements propositional logics of this kind in [QVR](https://quivers.dev/reference/qvr/). The truth values, the operations that interpret the connectives, and the standards for premises and conclusions are separate parameters of one functor, so that logics that differ in one of them can be compared with the others held fixed. The package applies the functor to obtain five three-valued logics: the strong Kleene logic K3, the logic of paradox LP, the mixed logics ST and TS, and Bochvar's logic. Entailment in each is decided by enumerating the valuations of the atoms of a judgment. The [root module](src/many_valued_logic.qvr.md) gives the sources for the five logics.

The strong and weak Kleene connectives also apply world by world to partial propositions over finitely many worlds, which are true at some worlds, false at others, and undefined at the rest.

Two-valued consequence appears in the package only as an instance of the same functor at the Boolean values, which the tests of `many_valued_logic.mixed` use as a check. The package has no proof calculus. Proofs and countermodels for classical propositional and first-order logic are the subject of the sibling [`classical_logic`](https://github.com/quivers-dev/logics/tree/main/packages/classical_logic) package.

## Getting started

Use Quivers >=0.96 with its `layers` extra, on Python 3.14 or later. From a checkout, set the `many_valued_logic` dependency of your project to the path of this package before running `qvr lock`. The following commands install Quivers and add the package by name from the directory that contains your project's `qvr.toml`, which requires that the package be available from the registry.

```sh
python -m pip install 'quivers[layers]>=0.96'
qvr add many_valued_logic
```

Import `many_valued_logic` in a QVR module. The [first worked example](src/many_valued_logic/examples/kleene_conjunction.qvr.md) contains a runnable QVR test, and each module is a [literate program](https://quivers.dev/reference/qvr/literate-modules/) whose tests `qvr test` runs.

## Interface

A client that wants one of the five logics uses `K3`, `LP`, `ST`, `TS` or `Bochvar` directly, each of which exports `entails`, `satisfies` and `value` over the formulas of `KleeneFormulas`. A client that wants another logic supplies a value set, an algebra of operations on its values, and a premise and a conclusion standard to `Mixed`. The following table lists the public modules in manifest order, the declarations each exports and the mathematical content of each.

| Module | Provides | Mathematical content |
|---|---|---|
| [`many_valued_logic`](src/many_valued_logic.qvr.md) | everything in `many_valued_logic.mixed` and `many_valued_logic.kleene` | the five logics compared |
| [`many_valued_logic.mixed`](src/many_valued_logic/mixed.qvr.md) | `ValueSet`, `TruthValues`, `DeMorganValues`, `Standard`, `Propositional`, `Mixed` | mixed consequence $\Gamma \vDash A$ iff every valuation meeting the premise standard on $\Gamma$ meets the conclusion standard on $A$; the laws of a bounded De Morgan algebra, checked at every assignment by the strict loader |
| [`many_valued_logic.kleene`](src/many_valued_logic/kleene.qvr.md) | `Kleene`, `KleeneSet`, `StrongKleene`, `WeakKleene`, `Strict`, `Tolerant`, `K3`, `LP`, `ST`, `TS`, `Bochvar`, `KleeneFormulas` | the strong and weak Kleene operations, checked at every pair of values |
| [`many_valued_logic.propositions`](src/many_valued_logic/propositions.qvr.md) | `Proposition`, `Partial`, `encode`, `decode`, `normalize`, `value_at`, `everywhere`, `classes`, `lift_unary`, `lift_binary`, `Model`, `world`, `Propositions(V)` with `negate`, `conjunct`, `disjunct`, `imply` and `denotation`, `Strong`, `Weak` | partial propositions as pairs $t \subseteq d$ of sets of worlds; operations on the Kleene values lifted world by world; the value of a formula at a world is its value in that world's valuation |
| [`many_valued_logic.algebra`](src/many_valued_logic/algebra.qvr.md) | `Bisemilattice`, `Involutive`, `Lattice`, `DeMorgan`, `KleeneAlgebra` | laws common to the strong and weak tables, with lattice absorption and the Kleene inequality checked at every assignment |

All operations are pure. Every formula has a value in every valuation, so satisfaction always has a status, and the verdict of `entails` is a Boolean. The cost of `entails` grows as the number of values raised to the number of distinct atoms in the judgment, since it visits every valuation of those atoms until one fails.

The [`logic`](https://github.com/quivers-dev/logics/tree/main/packages/logic) package gives the signatures that these logics implement and the structural laws against which the root module tests them.

## Examples

- [Falsehood and undefinedness](src/many_valued_logic/examples/kleene_conjunction.qvr.md) compares the strong and weak Kleene tables on a conjunction with one false and one undefined conjunct. The test expects the strong Kleene conjunction to be false and the weak one to be undefined.

## Checks

Run `qvr ci source --member many_valued_logic` at the workspace root to stage dependencies and check this package. With a lockfile in this package, `qvr test --no-cache src` runs the literate tests and properties. The properties range over the three Kleene values, and so each checks its claim at every assignment.

Run `python -m pytest -q checks` in this package for the host checks. They load every module with the strict loader `quivers.dsl.load`, which checks the equations of an ascribed signature at every assignment of a finite family. The command-line runner does not perform this check. They also check that the loader refuses the weak Kleene operations as an instance of `DeMorganValues`, reporting the failure of absorption at the values false and undefined. They check as well that the loader refuses a three-element table whose conjunction is commutative and absorptive but not associative, and a Python check in the same file verifies independently of QVR that this table satisfies the first four laws and fails associativity. They check as well that the loader refuses a three-element table whose conjunction is commutative and absorptive but not associative, and a Python check in the same file verifies independently of QVR that this table satisfies the first four laws and fails associativity.

## Versions

The manifest identifies version 0.1.0, which requires Quivers >=0.96. See the [changelog](CHANGELOG.md) for changes and migration notes.

## License

The package is distributed under the MIT License, with the copyright notice in the [package license](LICENSE).
