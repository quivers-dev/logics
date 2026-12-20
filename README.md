# Logics

Formal theories in linguistics, philosophy, and computer science use many logics, which differ in what counts as a formula, what a proof or a model is, and which steps of reasoning are allowed. This workspace provides several of them as [QVR](https://quivers.dev/reference/qvr/) packages. Each can be used alone, for instance to search for a proof in the Lambek calculus or to evaluate a formula in a finite model.

The packages share the signatures of `logic`, which describe the components a consumer can use across logics. A law checker can test reflexivity, monotonicity, or transitivity for the entailment relations that are expected to have them. A translation can likewise be checked for preservation of entailments and proofs.

## Packages

| Package | Provides | Mathematical content |
| --- | --- | --- |
| [`logic`](packages/logic) | signatures for logics (entailment, verdicts, contexts, proofs, models), laws checked on samples, consequence over a class of models, and translations between logics | reflexivity, monotonicity and transitivity of $\vdash$; $\Gamma \vDash A$ over a class; preservation and reflection of entailment by a translation |
| [`classical_logic`](packages/classical_logic) | classical propositional entailment and finite first-order semantics | truth tables and countervaluations, scoped natural deduction, quantification and equality in finite structures |
| [`many_valued_logic`](packages/many_valued_logic) | truth-value algebras and mixed consequence, with K3, LP, ST, TS and Bochvar; the Kleene connectives on partial propositions over finitely many worlds | De Morgan algebras; $\Gamma \vDash_{S,T} A$ with premise and conclusion standards; partial propositions as pairs $t \subseteq d$ of sets of worlds |
| [`dynamic_logic`](packages/dynamic_logic) | dynamic predicate logic in finite models | formulas as relations between assignments |
| [`lambda_calculus`](packages/lambda_calculus) | the simply typed lambda calculus with products, as a language and as a logic | Church and Curry typing; principal types; normalization; inhabitation |
| [`higher_order_logic`](packages/higher_order_logic) | higher-order logic over a vocabulary, in finite intensional models | formulas as typed terms of type $t$; propositions as sets of worlds |
| [`substructural_logic`](packages/substructural_logic) | sequent calculi with structured antecedents, the Lambek calculi, count invariance, and proofs as terms | $\mathbf{NL}$ with structural laws and postulates; residuated groupoids; the Curry-Howard translation |
| [`linear_logic`](packages/linear_logic) | first-order multiplicative intuitionistic linear logic and the translation of Lambek formulas into it | natural deduction and sequent search with unification; string positions as terms |

Each logic depends on `logic`. In addition, `higher_order_logic` and `substructural_logic` depend on `lambda_calculus`, and `linear_logic` depends on `substructural_logic`.

## Use a package

Install Quivers with the `layers` extra, then run `qvr add` with the name of a package from the directory that contains your project's `qvr.toml`.

```sh
python -m pip install 'quivers[layers]>=0.90'
qvr add lambda_calculus
```

## Check the source

With Quivers 0.92.0 installed, run `qvr ci layout`, then run
`qvr ci source --member lambda_calculus` or substitute another member name.
The source check links siblings by path and runs the examples in each
literate module.

[Releasing](RELEASING.md) describes the publication checks.
