# Context updates

A context update describes how an utterance changes the context in which the next one
is interpreted: an assertion adds to the common ground, and a question
becomes the question the conversation addresses. `context_updates` provides
discourse states for [QVR](https://quivers.dev/reference/qvr/) programs: a
probabilistic common ground, a stack of questions under discussion whose
type records each question's type, and the moves of asserting, asking, and
popping a question. The `context_updates.response` module reads the law of an answer from
the common ground and the question on top of the stack.

Each module is a [literate
program](https://quivers.dev/reference/qvr/literate-modules/) whose examples
`qvr test` checks.

## Add to a QVR project

Install Quivers with the `layers` extra using Python 3.14 or later, and run
`qvr add` from the directory containing your project's `qvr.toml`.

```sh
python -m pip install 'quivers[layers]>=0.89'
qvr add context_updates
```

## What the package provides

The [typed update algebra](context_updates/update.qvr.md) composes updates
whose intermediate state types agree. The discourse modules instantiate
these operations with a common ground and a typed stack. World weights,
question denotations, and links to responses remain parameters.

| Module | Provides | Mathematical content |
|---|---|---|
| [`context_updates`](context_updates.qvr.md) | `State`, `initial`, `assert`, `assert_mask`, `ask`, `push_question`, `pop_question` | context change; conditioning a finite or continuous common ground |
| [`context_updates.ground`](context_updates/ground.qvr.md) | `restrict_weights`, `conditional_mass`, the `Ground` effect, the `update` and `audit` handlers | conditioning unnormalized measures in log space |
| [`context_updates.qud`](context_updates/qud.qvr.md) | `Empty`, `Frame`, `push`, `pop` | a heterogeneous stack typed by its contents |
| [`context_updates.response`](context_updates/response.qvr.md) | answer laws, report densities, and response sampling | marginalization over worlds and caller-defined report laws |
| [`context_updates.response.slider`](context_updates/response/slider.qvr.md) and [`context_updates.response.ordered_beta`](context_updates/response/ordered_beta.qvr.md) | response laws for bounded scales | examples of how an answer predicts an observed rating |

## Modeling a discourse

Start with `context_updates.initial` from a common ground and a context. Write each
assertion's meaning as a function from a state to its evidence and a
successor state, and pass it to `context_updates.assert` with the restriction
that fits the common ground: `context_updates.ground.restrict_weights` for finite
worlds, or a restriction of a law for a continuous one. Ask a question with
`context_updates.ask`, and pop it with `context_updates.pop_question` when a response is
scored. The [root module](context_updates.qvr.md) works through a finite discourse
and a continuous one. The [response module](context_updates/response.qvr.md) uses
that state to score participants' reports about the question on top of
the stack.

[MIT license](LICENSE) · [References](REFERENCES.md) · [Changelog](CHANGELOG.md)
