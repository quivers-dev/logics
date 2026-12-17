# Context updates

A context update describes how an utterance changes the context in which the
next one is interpreted: an assertion adds to the common ground, and a
question becomes the question the conversation addresses. `context_updates`
provides such updates for [QVR](https://quivers.dev/reference/qvr/) programs.
Its discourse states hold a probabilistic common ground and a stack of
questions under discussion, and its response laws relate the answer to the
question on top of the stack to what a participant in an experiment reports.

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

World weights, question denotations, and the links from answers to responses
are parameters throughout.

| Module | Provides | Mathematical content |
|---|---|---|
| [`context_updates.update`](context_updates/update.qvr.md) | `Update`, `Outcome`, `then_with`, `map_value` | a state monad whose input and successor states may differ in type |
| [`context_updates`](context_updates.qvr.md) | `State`, `initial`, `assert`, `assert_mask`, `ask`, `push_question`, `pop_question` | context change; conditioning a finite or continuous common ground |
| [`context_updates.ground`](context_updates/ground.qvr.md) | `restrict_weights`, `conditional_mass`, the `Ground` effect, the `update` and `audit` handlers | conditioning unnormalized measures in log space |
| [`context_updates.qud`](context_updates/qud.qvr.md) | `Empty`, `Frame`, `push`, `pop` | a heterogeneous stack typed by its contents |
| [`context_updates.response`](context_updates/response.qvr.md) | answer laws, report densities, and response sampling | the pushforward of a common ground along a question, and marginalization over worlds |
| [`context_updates.response.slider`](context_updates/response/slider.qvr.md) | `bin_mass`, `polar_rating_log_probability` | censored and truncated normal laws over finitely many positions; mixture and centred links |
| [`context_updates.response.ordered_beta`](context_updates/response/ordered_beta.qvr.md) | `ordered_beta_components`, `ordered_beta_log_mass` | an ordered logit over the ends and the interior of a scale, with a beta law inside |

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
