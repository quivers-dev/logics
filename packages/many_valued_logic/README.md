# Many-valued logic

In classical logic every sentence is true or false. Many-valued logics add further truth values, for instance one for sentences that are undefined because a presupposition fails, or one for borderline cases of a vague predicate. Such a logic must say how the connectives treat the added values, and which values the premises and the conclusion of a valid argument may take.

`many_valued_logic` provides propositional logics of this kind in [QVR](https://quivers.dev/reference/qvr/). The truth values, the connectives, and the standards for premises and conclusions are separate parameters, so that logics that differ in one of them can be compared with the others held fixed. The package includes five three-valued logics: the strong Kleene logic K3, the logic of paradox LP, the mixed logics ST and TS, and Bochvar's logic. Entailment in each is decided by truth tables. The strong and weak Kleene connectives also apply world by world to partial propositions over finitely many worlds, which are true at some worlds, false at others, and undefined at the rest.

Each module is a [literate program](https://quivers.dev/reference/qvr/literate-modules/) whose examples `qvr test`
checks.

## Getting started

Use Quivers >=0.91 with its `layers` extra. In a local project, set the `many_valued_logic` dependency to the path of this package before running `qvr lock`. Import `many_valued_logic` in a QVR module. The [first worked example](src/many_valued_logic/examples/kleene_conjunction.qvr.md) contains a runnable QVR test.

## Interface

| Module | Provides | Mathematical content |
|---|---|---|
| [`many_valued_logic`](src/many_valued_logic.qvr.md) | everything in `many_valued_logic.mixed` and `many_valued_logic.kleene` | the five logics compared |
| [`many_valued_logic.mixed`](src/many_valued_logic/mixed.qvr.md) | `ValueSet`, `TruthValues`, `DeMorganValues`, `Standard`, `Propositional`, `Mixed` | mixed consequence $\Gamma \vDash A$ iff every valuation meeting the premise standard on $\Gamma$ meets the conclusion standard on $A$; the laws of a De Morgan algebra, checked at every assignment by the strict loader |
| [`many_valued_logic.kleene`](src/many_valued_logic/kleene.qvr.md) | `Kleene`, `KleeneSet`, `StrongKleene`, `WeakKleene`, `Strict`, `Tolerant`, `K3`, `LP`, `ST`, `TS`, `Bochvar`, `KleeneFormulas` | the strong and weak Kleene operations, checked at every pair of values |
| [`many_valued_logic.algebra`](src/many_valued_logic/algebra.qvr.md) | `Bisemilattice`, `Involutive`, `Lattice`, `DeMorgan`, `KleeneAlgebra` | laws common to the strong and weak tables, lattice absorption and the Kleene inequality checked at every assignment |
| [`many_valued_logic.propositions`](src/many_valued_logic/propositions.qvr.md) | `Proposition`, `Partial`, `lift_unary`, `lift_binary`, `Propositions(V)`: `negate`, `conjunct`, `disjunct`, `imply`, `denotation`; `Model`, `world`, `Strong`, `Weak` | partial propositions as pairs $t \subseteq d$ of sets of worlds; operations on the Kleene values lifted world by world; the value of a formula at a world is its value in that world's valuation |

### Add to a QVR project

Install Quivers with the `layers` extra using Python 3.14 or later, and run `qvr add` from the directory containing
your project's `qvr.toml`.

```sh
python -m pip install 'quivers[layers]>=0.90'
qvr add many_valued_logic
```

The [`logic`](https://github.com/quivers-dev/logics/tree/main/packages/logic) package gives the signatures these logics match and the laws they are tested against.

[MIT license](LICENSE) · [References](README.md) · [Changelog](CHANGELOG.md)

## Examples

- [Falsehood and undefinedness](src/many_valued_logic/examples/kleene_conjunction.qvr.md) The strong and weak Kleene tables disagree on whether falsehood settles a conjunction with an undefined conjunct.

## Checks

Run `qvr ci source --member many_valued_logic` at the workspace root to stage dependencies and check this package. With a lockfile in this package, `qvr test --no-cache src` runs the literate checks. Run `python -m pytest -q checks` in this package for the host checks.

## Versions

The manifest identifies version 0.1.0. See the [changelog](CHANGELOG.md) for changes and migration notes.

## License

[Package license](LICENSE).
