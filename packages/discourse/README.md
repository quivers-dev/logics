# Discourse

In a dynamic semantics a sentence changes the context in which the next one
is interpreted: an assertion adds to the common ground, and a question
becomes the question the conversation addresses. `discourse` provides
discourse states for [QVR](https://quivers.dev/reference/qvr/) programs: a
probabilistic common ground, a stack of questions under discussion whose
type records each question's type, and the moves of asserting, asking, and
popping a question.

Each module is a [literate
program](https://quivers.dev/reference/qvr/literate-modules/) whose examples
`qvr test` checks.

## Add to a QVR project

Install Quivers with the `layers` extra using Python 3.14 or later, and run
`qvr add` from the directory containing your project's `qvr.toml`.

```sh
python -m pip install 'quivers[layers]>=0.90'
qvr add discourse
```

## What the package provides

| Module | Provides | Mathematical content |
|---|---|---|
| [`discourse`](discourse.qvr.md) | `State`, `initial`, `assert`, `assert_mask`, `ask`, `push_question`, `pop_question` | context change; conditioning a finite or continuous common ground |
| [`discourse.ground`](discourse/ground.qvr.md) | `restrict_weights`, `conditional_mass`, the `Ground` effect, the `update` and `audit` handlers | conditioning unnormalized measures in log space |
| [`discourse.qud`](discourse/qud.qvr.md) | `Empty`, `Frame`, `push`, `pop` | a heterogeneous stack typed by its contents |

## Modeling a discourse

Start with `discourse.initial` from a common ground and a context. Write each
assertion's meaning as a function from a state to its evidence and a
successor state, and pass it to `discourse.assert` with the restriction
that fits the common ground: `discourse.ground.restrict_weights` for finite
worlds, or a restriction of a law for a continuous one. Ask a question with
`discourse.ask`, and pop it with `discourse.pop_question` when a response is
scored. The [root module](discourse.qvr.md) works through a finite discourse
and a continuous one. The
[`response`](https://github.com/quivers-dev/semantics/tree/main/packages/response)
package scores participants' answers to the question on top of the stack.

[MIT license](LICENSE) · [References](REFERENCES.md) · [Changelog](CHANGELOG.md)
