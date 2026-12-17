# Information states

Accounts of questions differ in whether a question denotes its possible
answers, its true answers, or the information that resolves it, but they can
be stated over the same family of propositions. `information_states` provides
that family for [QVR](https://quivers.dev/reference/qvr/) programs over
finitely many worlds, together with the states that support or settle a
proposition and the connectives that combine issues. A particular account is
a composition of these operations, and the package's examples build three.

Each module is a [literate
program](https://quivers.dev/reference/qvr/literate-modules/) whose examples
`qvr test` checks.

## Add to a QVR project

Install Quivers with the `layers` extra using Python 3.14 or later, and run
`qvr add` from the directory containing your project's `qvr.toml`.

```sh
python -m pip install 'quivers[layers]>=0.89'
qvr add information_states
```

## What the package provides

| Module | Provides | Mathematical content |
|---|---|---|
| [`information_states`](information_states.qvr.md) | `Issue`, `both`, `either`, `WorldSet`, `support`, `complement`, `settles` | issues as predicates of states; support as set inclusion; downward closure |
| [`information_states.alternatives`](information_states/alternatives.qvr.md) | `Alternatives`, `polar`, `restrict`, `verified`, `union`, `supports_some`, `settles_all` | indexed families of propositions and their world- and state-indexed views; the representation of downward-closed issues |

The connectives `both` and `either` accept any type of state, so an issue can
also be stated over a discourse record.

## Examples

| Example | Shows |
|---|---|
| [Possible and true answers](information_states/examples/alternative_answers.qvr.md) | the question denotations of Hamblin (1973) and Karttunen (1977) for polar and *wh*-questions |
| [Question resolution](information_states/examples/question_resolution.qvr.md) | resolution of polar, disjunctive, mention-some, and mention-all questions in inquisitive semantics |

## Related packages

The [`context_updates`](https://github.com/quivers-dev/semantics/tree/main/packages/context_updates)
package weights worlds by probability and places questions on a stack, and
[`partial_semantics`](https://github.com/quivers-dev/semantics/tree/main/packages/partial_semantics)
represents propositions that are undefined at some worlds.

[MIT license](LICENSE) · [References](REFERENCES.md) · [Changelog](CHANGELOG.md)
