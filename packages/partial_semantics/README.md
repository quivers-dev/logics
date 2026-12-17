# Partial semantics

A sentence whose presupposition fails is neither true nor false, and the
projection problem asks when a complex sentence is defined given when its
parts are. `partial_semantics` represents a partial proposition over
finitely many worlds as a pair of classical ones, following
[Beaver & Krahmer (2001)](https://doi.org/10.1023/A:1008371413822). It gives
three standard families of connectives on these pairs in
[QVR](https://quivers.dev/reference/qvr/), and an operation that builds any
other pointwise connective from a rule for truth and a rule for definedness.

The module is a [literate
program](https://quivers.dev/reference/qvr/literate-modules/) whose examples
`qvr test` checks.

## Add to a QVR project

Install Quivers with the `layers` extra using Python 3.14 or later, and run
`qvr add` from the directory containing your project's `qvr.toml`.

```sh
python -m pip install 'quivers[layers]>=0.89'
qvr add partial_semantics
```

## What the package provides

| Module | Provides | Mathematical content |
|---|---|---|
| [`partial_semantics`](partial_semantics.qvr.md) | `Partial`, `Projection`, `lift_binary`, `negate`, `conjunct`, `disjunct`, `imply`, `transplication`, `universally`, `existentially` | Strong, Middle, and Weak Kleene connectives; transplication; Strong Kleene quantifiers |

[MIT license](LICENSE) · [References](REFERENCES.md) · [Changelog](CHANGELOG.md)
