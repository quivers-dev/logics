# Questions

Theories of question meaning differ in what a question denotes: its
possible answers, its true answers, or the information states that resolve
it. `questions` gives all three for polar and *wh*-questions over a finite
model in [QVR](https://quivers.dev/reference/qvr/), so that a model of
judgments about questions can compare them over the same worlds.

The module is a [literate
program](https://quivers.dev/reference/qvr/literate-modules/) whose examples
`qvr test` checks.

## Add to a QVR project

Install Quivers with the `layers` extra using Python 3.14 or later, and run
`qvr add` from the directory containing your project's `qvr.toml`.

```sh
python -m pip install 'quivers[layers]>=0.90'
qvr add questions
```

## What the package provides

| Module | Provides | Content |
|---|---|---|
| [`questions`](questions.qvr.md) | `hamblin_polar`, `hamblin_wh`, `karttunen_polar_key`, `karttunen_true_alternatives`, `karttunen_wh_active`, `inquisitive_polar`, `inquisitive_who`, `inquisitive_open_disjunction`, `inquisitive_mention_all` | possible answers (Hamblin, 1973), true answers (Karttunen, 1977), and resolution conditions (inquisitive semantics) |

[MIT license](LICENSE) · [References](REFERENCES.md) · [Changelog](CHANGELOG.md)
