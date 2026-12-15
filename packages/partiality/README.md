# Partiality

A sentence whose presupposition fails is neither true nor false, and the
projection problem asks when a complex sentence is defined given when its
parts are. `partiality` encodes partial propositions over finitely many
worlds as pairs of classical ones, following Beaver & Krahmer (2001), and
provides the connectives of the main projection theories as policies of
one set of operations in [QVR](https://quivers.dev/reference/qvr/).

The module is a [literate
program](https://quivers.dev/reference/qvr/literate-modules/) whose examples
`qvr test` checks.

## Add to a QVR project

Install Quivers with the `layers` extra using Python 3.14 or later, and run
`qvr add` from the directory containing your project's `qvr.toml`.

```sh
python -m pip install 'quivers[layers]>=0.90'
qvr add partiality
```

## What the package provides

| Module | Provides | Content |
|---|---|---|
| [`partiality`](partiality.qvr.md) | `Partial`, `Projection`, `negate`, `conjunct`, `disjunct`, `imply`, `transplication`, `universally`, `existentially` | Strong, Middle, and Weak Kleene connectives; transplication; Strong Kleene quantifiers |

[MIT license](LICENSE) · [References](REFERENCES.md) · [Changelog](CHANGELOG.md)
