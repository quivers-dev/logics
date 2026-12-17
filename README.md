# Semantics

A semantic theory has to say what expressions denote, how the denotations of
parts combine, and how an utterance bears on the context in which it is used.
Theories that answer these questions differently nonetheless share much of
their machinery: terms and their types, sets of worlds, alternatives,
undefinedness, and changes of state. This workspace provides that machinery
as [QVR](https://quivers.dev/reference/qvr/) packages, so that an analysis can
be stated as a choice and combination of operations and then tested or fit to
data.

## Packages

| Package | Provides | Mathematical content |
| --- | --- | --- |
| [`lambda_calculus`](packages/lambda_calculus) | terms, normalization, principal type inference, and the composition of meanings that pass a state | the computational lambda calculus; delta rules; unification-based typing |
| [`categorial_semantics`](packages/categorial_semantics) | the combinators of categorial grammar and the semantic types of categories | the map $\tau(X/Y) = \tau(Y) \to \tau(X)$ from categories to types; log-linear weights of derivations |
| [`information_states`](packages/information_states) | families of alternatives, support and settlement, and the combination of issues | downward-closed predicates of states; $s \models p \iff s \subseteq p$ |
| [`partial_semantics`](packages/partial_semantics) | partial propositions, presupposition projection, and quantifiers | Strong, Middle, and Weak Kleene connectives on pairs $t \subseteq d$ |
| [`context_updates`](packages/context_updates) | discourse states, a probabilistic common ground, questions under discussion, and laws of experimental responses | conditioning of measures; state transitions with typed intermediate states |

`categorial_semantics` depends on `lambda_calculus` and on the
[`grammar`](https://github.com/quivers-dev/grammars/tree/main/packages/grammar)
and
[`categorial`](https://github.com/quivers-dev/grammars/tree/main/packages/categorial)
packages. The last three packages have no dependencies on the others and can be
used alone.

Particular theories appear in the packages as examples. Those of
`information_states`, for instance, build the possible answers of Hamblin, the
true answers of Karttunen, and the resolving states of inquisitive semantics
from the same family of alternatives.

## Use a package

Install Quivers with the `layers` extra, then run `qvr add` with the name of a
package from the directory that contains your project's `qvr.toml`.

```sh
python -m pip install 'quivers[layers]>=0.89'
qvr add information_states
```

## Interpret a grammar

Grammar formalisms differ in what they count as evidence that an expression is
well formed: a combinatory derivation, a proof in a type logic, or a sequence
of feature-checking operations. A grammar's *interpretation* takes evidence in
its own format, checks it, and returns a meaning or a diagnostic. The
workspace connects to such interpretations at two points:

1. If the interpretation returns a sign, a category paired with a lambda term,
   compose it with
   [`categorial_semantics.interpretation`](packages/categorial_semantics/categorial_semantics/interpretation.qvr.md).
2. If it returns a lambda term alone, compose it with
   [`lambda_calculus.translation`](packages/lambda_calculus/lambda_calculus/translation.qvr.md).

An interpretation may also return another kind of value directly, such as a
set of alternatives or a discourse update.

The [integration
checks](checks/grammar_interpretation_checks/grammar_interpretation_checks.qvr.md)
derive one clause in each of the
[`ccg`](https://github.com/quivers-dev/grammars/tree/main/packages/ccg),
[`tlg`](https://github.com/quivers-dev/grammars/tree/main/packages/tlg), and
[`mg`](https://github.com/quivers-dev/grammars/tree/main/packages/mg) packages
and confirm that the three meanings agree. A fourth check interprets a feature
graph in which two paths lead to the same node. This sharing is what a
formalism with reentrant structures would require of the interface, though
the workspace provides no adapter for such a formalism.

## Laws

A [Lean development](checks/lean/SemanticOperations.lean) proves three laws of
the operations:

1. Every downward-closed issue is the support predicate of a family of
   alternatives.
2. Every pointwise binary operation on three truth values is the lifting of a
   rule for truth and a rule for definedness.
3. Composition of context updates is associative, whatever the types of the
   intermediate states.

The proofs concern the mathematical definitions. The QVR implementations are
checked by the tests in each module.

## Check the source

With Quivers 0.90.0 installed, run `qvr ci layout`, then run
`qvr ci source --member lambda_calculus` or substitute another member name.
The source check links siblings by path and runs the examples in each
literate module.

[Releasing](RELEASING.md) describes the publication checks.
