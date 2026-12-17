# Lambda calculus

A compositional semantics computes the meaning of a sentence from the
meanings of its parts, and a program that compares, groups, or scores those
meanings needs them in a normal form. `lambda_calculus` provides lambda
terms for that purpose in [QVR](https://quivers.dev/reference/qvr/). Its
terms are those of the computational lambda calculus, extended by constants
and exact rationals, and its normalizer applies the structural laws of the
calculus together with any laws a semantic theory states for its own
constants. Further modules compose meanings that pass a state, reduce a
probabilistic vocabulary, and infer principal types under a signature that
the caller defines.

Each module is a [literate
program](https://quivers.dev/reference/qvr/literate-modules/): it states the
problem, defines the objects that address it, and gives the code with
examples that `qvr test` checks.

## Add to a QVR project

Install Quivers with the `layers` extra using Python 3.14 or later, and run
`qvr add` from the directory containing your project's `qvr.toml`.

```sh
python -m pip install 'quivers[layers]>=0.89'
qvr add lambda_calculus
```

## What the package provides

| Module | Provides | Mathematical content |
|---|---|---|
| [`lambda_calculus`](lambda_calculus.qvr.md) | terms, views, exact numbers, binders, normalization, the `Delta` effect | the computational lambda calculus with de Bruijn indices; beta, projection, and monad laws, with eta and surjective pairing on request |
| [`lambda_calculus.state`](lambda_calculus/state.qvr.md) | `pure` and `join` for meanings that read and update a state | the state monad transformer over a probability monad; lifting a closed combinator into it |
| [`lambda_calculus.reductions`](lambda_calculus/reductions.qvr.md) | reductions of arithmetic, logic, laws, probabilities, and records | delta rules; Bernoulli and Normal laws, mixtures and conditioning, and the laws of a store |
| [`lambda_calculus.typing`](lambda_calculus/typing.qvr.md) | types, constant signatures, and principal type inference | unification-based Curry typing for open and closed terms |
| [`lambda_calculus.typing.reduction`](lambda_calculus/typing/reduction.qvr.md) | type reduction and equality up to renaming | rewriting of types with named stack frames; equality up to a bijection of variables |
| [`lambda_calculus.typing.signatures`](lambda_calculus/typing/signatures.qvr.md) | signatures defined by tables | finite partial functions from names to types, and their overrides |
| [`lambda_calculus.translation`](lambda_calculus/translation.qvr.md) | `from_lambda`, `to_lambda` for terms of the standard QVR lambda representation | a homomorphism between two de Bruijn syntaxes and its partial inverse |

## Writing and normalizing a meaning

Build a term from `Variable`, `con`, `Number` (through `number`, which keeps
rationals in lowest terms), `unary`, and `binary`. Call `normalize` for the
normal form under all structural laws, or `beta_normal` to leave eta redexes
in place. To make constants compute, either call
`lambda_calculus.reductions.normalize_primitives` or write a handler of
`lambda_calculus.Delta` and run `normalize_with_delta` under it; the [root
module](lambda_calculus.qvr.md#normalization) shows a handler that doubles numbers.

## Composing dynamic meanings

A meaning that reads or changes a discourse state is a term
$\lambda s.\ \ldots$ from a state to a law over a value and a state. Use
`lambda_calculus.state.pure` for a meaning that only returns a value, and
`lambda_calculus.state.join` to combine two constituents by a combinator such as
forward application. The [state module](lambda_calculus/state.qvr.md) works through
a pronoun that reads a field of the state.

## Related packages

The [`categorial_semantics`](https://github.com/quivers-dev/semantics/tree/main/packages/categorial_semantics)
package gives the combinators of categorial grammar as terms, and the
[`context_updates`](https://github.com/quivers-dev/semantics/tree/main/packages/context_updates)
package defines context states and their updates.

[MIT license](LICENSE) · [References](REFERENCES.md) · [Changelog](CHANGELOG.md)
