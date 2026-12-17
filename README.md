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
| [`pds_terms`](packages/pds_terms) | terms, normalization, principal type inference, and the composition of meanings that pass a state | the computational lambda calculus; delta rules; unification-based typing |
| [`categorial_semantics`](packages/categorial_semantics) | the combinators of categorial grammar and the semantic types of categories | the map $\tau(X/Y) = \tau(Y) \to \tau(X)$ from categories to types; log-linear weights of derivations |
| [`information_states`](packages/information_states) | families of alternatives, support and settlement, and the combination of issues | downward-closed predicates of states; $s \models p \iff s \subseteq p$ |
| [`partial_semantics`](packages/partial_semantics) | partial propositions, presupposition projection, and quantifiers | Strong, Middle, and Weak Kleene connectives on pairs $t \subseteq d$ |
| [`context_updates`](packages/context_updates) | discourse states, a probabilistic common ground, questions under discussion, and laws of experimental responses | conditioning of measures; state transitions with typed intermediate states |
| [`logic`](packages/logic) | signatures for logics (entailment, verdicts, contexts, proofs, models), laws checked on samples, consequence over a class of models, and translations between logics | reflexivity, monotonicity and transitivity of $\vdash$; $\Gamma \vDash A$ over a class; preservation and reflection of entailment by a translation |
| [`many_valued_logic`](packages/many_valued_logic) | truth-value algebras and mixed consequence, with K3, LP, ST, TS and Bochvar | De Morgan algebras; $\Gamma \vDash_{S,T} A$ with premise and conclusion standards |
| [`dynamic_logic`](packages/dynamic_logic) | dynamic predicate logic in finite models | formulas as relations between assignments |
| [`lambda_calculus`](packages/lambda_calculus) | the simply typed lambda calculus with products, as a language and as a logic | Church and Curry typing; principal types; normalization; inhabitation |
| [`higher_order_logic`](packages/higher_order_logic) | higher-order logic over a vocabulary, in finite intensional models | formulas as typed terms of type $t$; propositions as sets of worlds |
| [`substructural_logic`](packages/substructural_logic) | sequent calculi with structured antecedents, the Lambek calculi, count invariance, and proofs as terms | $\mathbf{NL}$ with structural laws and postulates; residuated groupoids; the Curry-Howard translation |
| [`linear_logic`](packages/linear_logic) | first-order multiplicative intuitionistic linear logic and the translation of Lambek formulas into it | natural deduction and sequent search with unification; string positions as terms |

`categorial_semantics` depends on `pds_terms` and on the
[`grammar`](https://github.com/quivers-dev/grammars/tree/main/packages/grammar)
and
[`categorial`](https://github.com/quivers-dev/grammars/tree/main/packages/categorial)
packages. `information_states`, `partial_semantics` and `context_updates` have
no dependencies on the others and can be used alone. The logic packages depend
on `logic`; `higher_order_logic` also depends on `lambda_calculus`,
`substructural_logic.curry_howard` on `lambda_calculus`, and `linear_logic` on
`substructural_logic`.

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
   [`pds_terms.translation`](packages/pds_terms/pds_terms/translation.qvr.md).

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

## Check the source

With Quivers 0.90.0 installed, run `qvr ci layout`, then run
`qvr ci source --member pds_terms` or substitute another member name.
The source check links siblings by path and runs the examples in each
literate module.

[Releasing](RELEASING.md) describes the publication checks.
