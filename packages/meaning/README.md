# Meaning

A compositional semantics computes the meaning of a sentence from the
meanings of its parts, and a program that compares, groups, or scores those
meanings needs them in a normal form. `meaning` provides lambda terms for
that purpose in [QVR](https://quivers.dev/reference/qvr/): the terms of
the computational lambda calculus with constants and exact rationals,
structural normalization, a hook through which a semantic theory adds
reductions of its own constants, the state-passing composition of dynamic
meanings, and the reductions of a standard probabilistic vocabulary.

Each module is a [literate
program](https://quivers.dev/reference/qvr/literate-modules/): it states the
problem, defines the objects that address it, and gives the code with
examples that `qvr test` checks.

## Add to a QVR project

Install Quivers with the `layers` extra using Python 3.14 or later, and run
`qvr add` from the directory containing your project's `qvr.toml`.

```sh
python -m pip install 'quivers[layers]>=0.89'
qvr add meaning
```

## What the package provides

| Module | Provides | Mathematical content |
|---|---|---|
| [`meaning`](meaning.qvr.md) | terms, views, exact numbers, binders, normalization, the `Delta` effect | the computational lambda calculus with de Bruijn indices; beta, projection, and monad laws, with eta and surjective pairing on request |
| [`meaning.state`](meaning/state.qvr.md) | `pure` and `join` for meanings that read and update a state | the state monad transformer over a probability monad; lifting a combinator into it |
| [`meaning.reductions`](meaning/reductions.qvr.md) | reductions of arithmetic, logic, laws, probabilities, and records | delta rules; Bernoulli and Normal laws, mixtures, and the laws of a store |

## Writing and normalizing a meaning

Build a term from `Variable`, `con`, `Number` (through `number`, which keeps
rationals in lowest terms), `unary`, and `binary`. Call `normalize` for the
normal form under all structural laws, or `beta_normal` to leave eta redexes
in place. To make constants compute, either call
`meaning.reductions.normalize_primitives` or write a handler of
`meaning.Delta` and run `normalize_with_delta` under it; the [root
module](meaning.qvr.md#normalization) shows a handler that doubles numbers.

## Composing dynamic meanings

A meaning that reads or changes a discourse state is a term
$\lambda s.\ \ldots$ from a state to a law over a value and a state. Use
`meaning.state.pure` for a meaning that only returns a value, and
`meaning.state.join` to combine two constituents by a combinator such as
forward application. The [state module](meaning/state.qvr.md) works through
a pronoun that reads a field of the state.

## Related packages

[`typing`](https://github.com/quivers-dev/semantics/tree/main/packages/typing) infers the types of these terms,
[`composition`](https://github.com/quivers-dev/semantics/tree/main/packages/composition) gives the combinators of
categorial grammar as terms, and [`discourse`](https://github.com/quivers-dev/semantics/tree/main/packages/discourse)
defines the states that meanings update.

[MIT license](LICENSE) · [References](REFERENCES.md) · [Changelog](CHANGELOG.md)
