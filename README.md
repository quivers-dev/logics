# Logics

[![Check](https://github.com/quivers-dev/logics/actions/workflows/check.yml/badge.svg?branch=main)](https://github.com/quivers-dev/logics/actions/workflows/check.yml)

Formal theories in linguistics, philosophy, and computer science are stated in many logics, which differ in what counts as a formula, in what a proof or a model is, and in which steps of reasoning are allowed. This workspace provides several of these logics as [QVR](https://quivers.dev/reference/qvr/) packages. Each package can be used alone, for instance to search for a proof in the Lambek calculus or to evaluate a formula in a finite model.

The packages share the signatures of `logic`, which describe the components a client can use in the same way across logics: formulas, entailment, proofs, search, and models. A law checker written against those signatures tests reflexivity, monotonicity, or transitivity on sampled judgments of any entailment relation that is expected to have the property, and a translation between two logics can be tested for preservation of entailments and proofs on sampled judgments in the same way.

The collection covers a shared interface for logics, classical propositional and first-order logic, several many-valued logics, dynamic predicate logic, the simply typed lambda calculus, higher-order logic in finite intensional models, the Lambek calculi, and first-order multiplicative intuitionistic linear logic.

## Getting started

The checks run on Python 3.14 with Quivers 0.100.0 and its `layers` extra, which `python -m pip install 'quivers[layers]>=0.100'` installs.

In a checkout, run `qvr ci layout` at the workspace root to list the members and check their manifests. Then run `qvr ci source --member logic_models` to build and test the client [Semantic consequence in two classical languages](examples/logic_models/src/logic_models.qvr.md) against the packages in the checkout. The expected result is that its three tests pass. Two of them find a countermodel through the shared model-class interface, and the third finds a valuation that gives the judgment no value.

### Use a package

Install Quivers with the `layers` extra using Python 3.14 or later, and run `qvr add` from the directory that contains the project's `qvr.toml`, with the name of one package, as `logics/lambda_calculus` below, or with `--workspace` for every member.

```sh
python -m pip install 'quivers[layers]>=0.100'
qvr add logics/lambda_calculus
qvr add --workspace logics
```

## Packages

The table below lists the members in dependency order, each with its purpose, its mathematical content, and the siblings it depends on directly. No member has an optional integration.

| Member | Purpose | Mathematical content | Direct siblings |
| --- | --- | --- | --- |
| [`logic`](packages/logic/README.md) | Signatures for formulas, entailment, proofs, search, and models, with checks of structural laws, soundness, and completeness on sampled judgments and finite classes of models. | reflexivity, monotonicity, and transitivity of $\vdash$; $\Gamma \vDash A$ over a class; preservation and reflection of entailment by a translation | None |
| [`classical_logic`](packages/classical_logic/README.md) | Classical propositional logic, with truth-table entailment and natural deduction, and first-order logic with equality, with evaluation in finite structures and checked derivations. | truth tables and countervaluations, scoped natural deduction, quantification and equality in finite structures | `logic` |
| [`dynamic_logic`](packages/dynamic_logic/README.md) | Dynamic predicate logic, in which a formula denotes a relation between assignments and an indefinite can bind a later pronoun, with entailment as consequence over finite models. | formulas as relations between assignments | `logic` |
| [`lambda_calculus`](packages/lambda_calculus/README.md) | The simply typed lambda calculus with arrow, product, and unit types: checking of Church terms, principal types for Curry terms, normalization, and search for inhabitants, reading types as intuitionistic formulas. | Church and Curry typing; principal types; normalization; inhabitation | `logic` |
| [`higher_order_logic`](packages/higher_order_logic/README.md) | Evaluation of simply typed lambda terms in finite intensional models, with propositions as sets of worlds and entailment over classes of models. | formulas as typed terms of type $t$; propositions as sets of worlds | `logic`, `lambda_calculus` |
| [`many_valued_logic`](packages/many_valued_logic/README.md) | K3, LP, ST, TS, and Bochvar logic, each built by one functor from a truth-value algebra and standards for premises and conclusions. | De Morgan algebras; $\Gamma \vDash_{S,T} A$ with premise and conclusion standards; partial propositions as pairs $t \subseteq d$ of sets of worlds | `logic` |
| [`substructural_logic`](packages/substructural_logic/README.md) | Sequent calculi with structured antecedents that are generic in the language of formulas, including the Lambek calculi, with proof search, proof checking, and proofs as lambda terms. | $\mathbf{NL}$ with structural laws and postulates; residuated groupoids; the Curry-Howard translation | `logic`, `lambda_calculus` |
| [`linear_logic`](packages/linear_logic/README.md) | First-order multiplicative intuitionistic linear logic (MILL1), in which predicates take string positions as arguments, and the translation of Lambek formulas into it. | natural deduction and sequent search with unification; string positions as terms | `logic`, `substructural_logic` |

## Examples

- [Semantic consequence in two classical languages](examples/logic_models/src/logic_models.qvr.md), in `examples/logic_models`, applies one interface for classes of models to both a propositional and a first-order evaluator. It uses `logic` and `classical_logic`. Run `qvr ci source --member logic_models` at the workspace root to check it.

## Development

Publishable members are the directories under `packages/`, listed in dependency order in `qvr-workspace.toml`, and external clients are under `examples/` and registered in `.github/qvr-ci.toml`. Each member is a library with its own manifest, README, changelog, and license, and each of its modules is a literate program whose tests `qvr test` runs.

Run `qvr ci layout` at the workspace root to check the manifests, and `qvr ci source --member MEMBER` for each member and registered client. The source check stages the sibling dependencies of the member by path, builds it, and runs the tests in its literate modules. The members are reusable libraries, so `qvr.lock` is not tracked and each check resolves dependencies afresh. The checks need no data. Continuous integration runs them on Linux.

The host check `python -m pytest -q checks/test_layout.py`, also run at the workspace root, compares the Quivers version in the install commands of each README with the member's manifest and checks the headings of each changelog. The layout job of the continuous-integration workflow also runs it. [Releases](#releases) describes the checks that run before publication.

## Releases

The versioning unit is the workspace release, which records a Git commit and the selected version of each member. Member versions are set in the members' `qvr.toml` files and the workspace version in `.github/qvr-ci.toml`, which gives 0.1.0 for the initial release. Lockfiles are not tracked. The [workspace changelog](CHANGELOG.md) records changes shared by the members, and each member's changelog records its own.

### Checks before a release

On pull requests and pushes to `main`, the layout job checks the member manifests. For each member, a build job builds it against its path-linked siblings, its literate checks are divided into shares that run as parallel jobs on Linux, and a result job passes only when the build and every share have passed. The setup action pins the Quivers release that every check and publication job installs.

The members depend only on one another, so the source checks stage no other workspace. The release plan uses the published dependencies given in the member manifests.

### Publishing a GitHub release

1. Set each changed member's version and changelog, raise dependency
   minimums where required, and set the workspace version in
   `.github/qvr-ci.toml`. Review any [provenance claims](#provenance-claims)
   for that version before merging.
2. Merge to `main` and wait for the layout job and the result job of every
   member to pass on the merge commit.
3. Tag that commit `vMAJOR.MINOR.PATCH` and publish a stable GitHub
   release. For the initial release, save the notes as `release-notes.md`
   and use these commands.

   ```sh
   git tag -a v0.1.0 -m "Logics 0.1.0"
   git push origin v0.1.0
   gh release create v0.1.0 --verify-tag --title "Logics 0.1.0" --notes-file release-notes.md
   ```

4. The verified-tag job writes a publication plan, and the publisher then
   writes the member records before the workspace record. Publication starts
   without an approval step, so publish the GitHub release only when the
   members are ready.
5. The public verification job installs the published workspace and its
   members in a fresh consumer.

A publication that is resumed after an interruption reuses the records that already match the source and versions of the plan.

### Publishing credential

Set `QVR_ATPROTO_APP_PASSWORD` as a secret in the `package-index` environment, using a dedicated app password for `quivers.dev`, and configure the environment to permit only version tags. Only the publishing step receives the password. The Quivers reference describes [package publication and grants](https://quivers.dev/reference/qvr/packages/#publish-and-grant-a-name).

### Provenance claims

The sequent calculus of `substructural_logic` and the first-order proofs of `linear_logic` derive from `@quivers.dev/grammars/tlg` 0.3.0. The split is partial, since `tlg` continues in the Grammars workspace, where it depends on both libraries.

To review the split, draft a [provenance claim](https://quivers.dev/reference/qvr/packages/#splits-and-merges) from the published interface of `tlg` and the two interfaces in this checkout.

```sh
qvr ci provenance-draft --claim split_tlg \
  --from '@did:plc:f5ikyd5ukm7tugfwrqb5mbpq/grammars/tlg@0.3.0' \
  --to substructural_logic --to linear_logic
```

Review the inferred symbol pairs and each path under `unaccounted`. A symbol that remains in `tlg` falls outside the split unless a member also derives from it. Once the map has been checked, save the declaration for the target release under `.github/provenance/` and list it in `[provenance].claims` in `.github/qvr-ci.toml`. The release jobs check, publish, and verify the declarations for that version.

The workflow `.github/workflows/draft-tlg.yml` checks the declaration in `.github/review/split-tlg.json` with `qvr ci provenance-check` and publishes no record. It runs on a push that changes the workflow, the setup action, or `.github/review/`.

## License

The workspace and each of its members are distributed under the MIT License, copyright Aaron Steven White. See the [workspace license](LICENSE) and the `LICENSE` file of each member. The workspace includes no third-party material under other terms.
