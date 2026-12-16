# Semantics

QVR packages for compositional and probabilistic semantics. The members
cover:
- a typed lambda calculus for meanings;
- type inference and the types of categorial grammar;
- the combinators of semantic composition;
- discourse states with a probabilistic common ground and a typed stack of questions;
- response models that link the question under discussion to judgment data;
- question denotations;
- partial propositions with presupposition projection.

Each member is a [literate
program](https://quivers.dev/reference/qvr/literate-modules/): its modules
state the problem they address, define the objects that address it, and
give the code with examples that `qvr test` checks.

## Members

| Package | Modules | Content |
|---|---|---|
| [`meaning`](packages/meaning) | `meaning`, `meaning.state`, `meaning.reductions` | lambda terms with de Bruijn indices; normalization with delta rules defined by the client; state-passing composition; reductions of arithmetic, logic, laws, and records |
| [`typing`](packages/typing) | `typing`, `typing.reduction`, `typing.signatures` | principal type inference; type-level stack reduction; equality up to renaming; tabulated signatures |
| [`composition`](packages/composition) | `composition`, `composition.weights`, `composition.types`, `composition.lambda` | application and composition combinators; rule-count weights; the semantic types of categories; translation between grammar terms and meanings |
| [`discourse`](packages/discourse) | `discourse`, `discourse.ground`, `discourse.qud` | discourse states; conditioning a common ground; a typed question stack |
| [`response`](packages/response) | `response`, `response.slider`, `response.ordered_beta` | answer laws for the question under discussion; slider and ordered beta measurement models |
| [`questions`](packages/questions) | `questions` | Hamblin, Karttunen, and inquisitive question denotations |
| [`partiality`](packages/partiality) | `partiality` | partial propositions; strong, left-to-right, and cumulative projection |

```mermaid
flowchart BT
    typing["typing"] --> meaning["meaning"]
    composition["composition"] --> meaning
    composition --> typing
    composition --> categorial["categorial (quivers-dev)"]
    response["response"] --> discourse["discourse"]
    questions["questions"]
    partiality["partiality"]
```

An arrow points from a package to one it depends on. `questions` and
`partiality` stand alone.

## Use

Install Quivers with the `layers` extra using Python 3.14 or later, and add
the members you need from the directory containing your project's
`qvr.toml`:

```sh
python -m pip install 'quivers[layers]>=0.89'
qvr add meaning typing composition
```

## Develop

Each member is checked against its siblings from source:

```sh
qvr ci layout
qvr ci source --member typing
```

[RELEASING.md](RELEASING.md) describes how the workspace is released.

[MIT license](LICENSE)
