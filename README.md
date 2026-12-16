# Semantics

QVR packages for constructing semantic interpretations. The workspace
provides a term language, a bridge from categorial proofs, operations on
information states and alternatives, partial values, and discourse updates.
The examples show how semantic accounts can choose and combine these
operations.

## Shared representations and composition

| Package | Provides |
| --- | --- |
| [`lambda_calculus`](packages/lambda_calculus) | Lambda terms, principal type inference, normalization, and rules for terms that pass state |
| [`categorial_semantics`](packages/categorial_semantics) | Semantic types for categories and composition of meanings along a categorial derivation |

## Semantic operations

| Package | Provides |
| --- | --- |
| [`information_states`](packages/information_states) | Indexed alternatives, support and settlement, and issue composition |
| [`partial_semantics`](packages/partial_semantics) | Partial propositions and strong, left-to-right, and cumulative presupposition projection |
| [`context_updates`](packages/context_updates) | Typed state composition, common-ground restriction, question stacks, and response laws |

A single family of alternatives can produce a world-indexed answer relation
or a test for whether an information state settles the issue. A consumer
chooses which view it needs and can combine issues when their state types
agree.

## Interpret a grammar

A grammar's interpretation provides the evidence type and the meaning it
produces. For a grammar that produces categorial signs, use
[`categorial_semantics.interpretation`](packages/categorial_semantics/categorial_semantics/interpretation.qvr.md).
For a grammar that produces standard QVR lambda terms, compose its
interpretation with
[`lambda_calculus.translation`](packages/lambda_calculus/lambda_calculus/translation.qvr.md).
An interpretation can also produce a domain-specific value directly, such
as a set of alternatives or a discourse update.

The evidence can contain a TAG derivation and its derived tree, LFG
structures with their correspondences, or an HPSG feature graph with
reentrancies. Each grammar defines how that evidence determines its
meaning. The [integration checks](checks/grammar_interpretation_checks)
exercise the CCG, TLG, and MG adapters and a graph with two paths to
the same node.

## Representation laws

[The Lean checks](checks/lean/SemanticOperations.lean) establish three
properties of the operations used by the examples. Every downward-closed
issue is the support predicate of a family of alternatives. Independent
truth and definedness rules recover any pointwise operation on partial
truth values. Context-update composition is associative with matching
intermediate state types. QVR tests exercise the corresponding operations
and the example analyses.

## Use a package

Install [Quivers](https://quivers.dev), then run `qvr add` with the member name
in the project that uses it. Run `qvr add information_states`, for instance,
then import `information_states` in QVR.

## Check the source

With Quivers 0.90.0 installed, run `qvr ci layout`, then run
`qvr ci source --member lambda_calculus` or substitute another member name.
The source check links siblings by path and runs the examples in each
literate module.

[Releasing](RELEASING.md) describes the publication checks.
