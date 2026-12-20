# Substructural logic

In classical logic, premises can be reordered, reused, or ignored. Substructural logics restrict these operations. The Lambek calculi do so to model grammar: if words are premises and their categories are formulas, a sentence is well formed when its category can be proved from the categories of its words, each used once and in order.

`substructural_logic` provides proof systems of this kind in [QVR](https://quivers.dev/reference/qvr/). The most restrictive one treats the premises as a tree, and operations such as reordering or regrouping can be added one at a time, for all premises or only for marked ones. The package searches for proofs, checks a proof independently of the search, and translates proofs to lambda terms, which gives each derivation a meaning. The proof systems apply to any language of formulas with the connectives they need, and a language of multimodal Lambek formulas is included.

Each module is a [literate program](https://quivers.dev/reference/qvr/literate-modules/) whose examples `qvr test`
checks.

## Getting started

Use Quivers >=0.91 with its `layers` extra. In a local project, set the `substructural_logic` dependency to the path of this package before running `qvr lock`. Import `substructural_logic` in a QVR module. The [first worked example](src/substructural_logic/examples/lambek_equality.qvr.md) contains a runnable QVR test.

## Interface

| Module | Provides | Mathematical content |
|---|---|---|
| [`substructural_logic`](src/substructural_logic.qvr.md) | `Shape`, `Formulas` | the connectives $/, \backslash, \bullet, \Diamond, \Box^{\downarrow}, \mathbf{1}, \wedge, \vee$ as a view of any language of formulas |
| [`substructural_logic.algebra`](src/substructural_logic/algebra.qvr.md) | `NL`, `NLP`, `L`, `LP`, `Unital`, `MarkedExchange`, `MeetOrder`, `Residuated`, `Modal` | structural equations and adjunctions checked in finite models, including the product of subsets of a two-element groupoid |
| [`substructural_logic.sequents`](src/substructural_logic/sequents.qvr.md) | `Sequents(F)`: `Calculus`, `Structure`, `Sequent`, `steps`, `search`, `prove`, `check`, `diagnose` | cut-free sequent calculi over $\mathbf{NL}$ with structural laws and postulates; proof search; a certificate checker that does not use search |
| [`substructural_logic.lambek`](src/substructural_logic/lambek.qvr.md) | `Formula`, `Mode`, `LambekFormulas`, `Calc`, `Groupoid`, `Logic`, `NL`, `Lambek` | multimodal Lambek formulas; $\mathbf{NL}$ and $\mathbf{L}$ as logics; powerset residuated groupoid models |
| [`substructural_logic.count`](src/substructural_logic/count.qvr.md) | `Count(F)`: `count`, `order`, `balance`, `search` | count invariance $\sharp_p(\Gamma) = \sharp_p(A)$ and a search screened by it |
| [`substructural_logic.curry_howard`](src/substructural_logic/curry_howard.qvr.md) | `CurryHoward(F, A)`: `type_of`, `term`, `meaning`, `ToChurch`, `ToCurry` | certificates as typed lambda terms, a proof translation into [`lambda_calculus`](https://github.com/quivers-dev/logics/tree/main/packages/lambda_calculus) |

### Add to a QVR project

Install Quivers with the `layers` extra using Python 3.14 or later, and run `qvr add` from the directory containing
your project's `qvr.toml`.

```sh
python -m pip install 'quivers[layers]>=0.90'
qvr add substructural_logic
```

The logics match the signatures of the [`logic`](https://github.com/quivers-dev/logics/tree/main/packages/logic) package, which states the laws they are tested against.

[MIT license](LICENSE) · [References](README.md) · [Changelog](CHANGELOG.md)

## Examples

- [Comparing categories with reversed arguments](src/substructural_logic/examples/lambek_equality.qvr.md) The syntactic equality operation distinguishes the two divisions, so changing the direction of a slash changes a formula.

## Checks

Run `qvr ci source --member substructural_logic` at the workspace root to stage dependencies and check this package. With a lockfile in this package, `qvr test --no-cache src` runs the literate checks.

## Versions

The manifest identifies version 0.1.0. See the [changelog](CHANGELOG.md) for changes and migration notes.

## License

[Package license](LICENSE).
