# Logics

Formal theories in linguistics, philosophy and computer science are stated in many logics, which differ in what counts as a formula, in what a proof or a model is, and in which steps of reasoning are allowed. This workspace provides several of these logics as [QVR](https://quivers.dev/reference/qvr/) packages. Each package can be used alone, for instance to search for a proof in the Lambek calculus or to evaluate a formula in a finite model.

The packages share the signatures of `logic`, which describe the components a client can use in the same way across logics: formulas, entailment, proofs, search and models. A law checker written against those signatures tests reflexivity, monotonicity or transitivity on sampled judgments of any entailment relation that is expected to have the property, and a translation between two logics can be tested for preservation of entailments and proofs on sampled judgments in the same way.

## Getting started

The collection covers a shared interface for logics, classical propositional and first-order logic, several many-valued logics, dynamic predicate logic, the simply typed lambda calculus, higher-order logic in finite intensional models, the Lambek calculi and first-order multiplicative intuitionistic linear logic. The checks run on Python 3.14 with Quivers 0.92.0 and its `layers` extra, which `python -m pip install 'quivers[layers]==0.92.0'` installs.

In a checkout, run `qvr ci layout` at the workspace root to list the members and check their manifests. Then run `qvr ci source --member logic_models` to build and test the client [Semantic consequence in two classical languages](examples/logic_models/src/logic_models.qvr.md) against the packages in the checkout. The expected result is that its two tests pass, each of which finds a countermodel through the shared model-class interface.

## Packages

The table below lists the members in dependency order, each with its purpose and the siblings it depends on directly. No member has an optional integration.

| Member | Purpose | Direct siblings |
| --- | --- | --- |
| [`logic`](packages/logic/README.md) | Signatures for formulas, entailment, proofs, search and models, with checks of structural laws, soundness and completeness on sampled judgments and finite classes of models. | None |
| [`classical_logic`](packages/classical_logic/README.md) | Classical propositional logic, with truth-table entailment and natural deduction, and first-order logic with equality, with evaluation in finite structures and checked derivations. | `logic` |
| [`dynamic_logic`](packages/dynamic_logic/README.md) | Dynamic predicate logic, in which a formula denotes a relation between assignments and an indefinite can bind a later pronoun, with entailment as consequence over finite models. | `logic` |
| [`lambda_calculus`](packages/lambda_calculus/README.md) | The simply typed lambda calculus with arrow, product and unit types: checking of Church terms, principal types for Curry terms, normalization, and search for inhabitants, reading types as intuitionistic formulas. | `logic` |
| [`higher_order_logic`](packages/higher_order_logic/README.md) | Evaluation of simply typed lambda terms in finite intensional models, with propositions as sets of worlds and entailment over classes of models. | `logic`, `lambda_calculus` |
| [`many_valued_logic`](packages/many_valued_logic/README.md) | K3, LP, ST, TS and Bochvar logic, each built by one functor from a truth-value algebra and standards for premises and conclusions. | `logic` |
| [`substructural_logic`](packages/substructural_logic/README.md) | Sequent calculi with structured antecedents that are generic in the language of formulas, including the Lambek calculi, with proof search, proof checking and proofs as lambda terms. | `logic`, `lambda_calculus` |
| [`linear_logic`](packages/linear_logic/README.md) | First-order multiplicative intuitionistic linear logic (MILL1), in which predicates take string positions as arguments, and the translation of Lambek formulas into it. | `logic`, `substructural_logic` |

## Examples

- [Semantic consequence in two classical languages](examples/logic_models/src/logic_models.qvr.md), in `examples/logic_models`, asks whether one interface for classes of models serves both a propositional and a first-order evaluator. It uses `logic` and `classical_logic`. Run `qvr ci source --member logic_models` at the workspace root to check it.

## Development

Publishable members are the directories under `packages/`, listed in dependency order in `qvr-workspace.toml`, and external clients are under `examples/` and registered in `.github/qvr-ci.toml`. Each member is a library with its own manifest, README, changelog and license, and each of its modules is a literate program whose tests `qvr test` runs.

Run `qvr ci layout` at the workspace root to check the manifests, and `qvr ci source --member MEMBER` for each member and registered client. The source check stages the sibling dependencies of the member by path, builds it and runs the tests in its literate modules. The members are reusable libraries, so `qvr.lock` is not tracked and each check resolves dependencies afresh. The checks need no data and run on Linux and macOS.

### Mathematical content

The table below pairs what each package provides with the mathematical objects it implements.

| Package | Provides | Mathematical content |
| --- | --- | --- |
| [`logic`](packages/logic/README.md) | signatures for logics (entailment, verdicts, contexts, proofs, models), laws checked on samples, consequence over a class of models, and translations between logics | reflexivity, monotonicity and transitivity of $\vdash$; $\Gamma \vDash A$ over a class; preservation and reflection of entailment by a translation |
| [`classical_logic`](packages/classical_logic/README.md) | classical propositional entailment and finite first-order semantics | truth tables and countervaluations, scoped natural deduction, quantification and equality in finite structures |
| [`many_valued_logic`](packages/many_valued_logic/README.md) | truth-value algebras and mixed consequence, with K3, LP, ST, TS and Bochvar; the Kleene connectives on partial propositions over finitely many worlds | De Morgan algebras; $\Gamma \vDash_{S,T} A$ with premise and conclusion standards; partial propositions as pairs $t \subseteq d$ of sets of worlds |
| [`dynamic_logic`](packages/dynamic_logic/README.md) | dynamic predicate logic in finite models | formulas as relations between assignments |
| [`lambda_calculus`](packages/lambda_calculus/README.md) | the simply typed lambda calculus with products, as a language and as a logic | Church and Curry typing; principal types; normalization; inhabitation |
| [`higher_order_logic`](packages/higher_order_logic/README.md) | higher-order logic over a vocabulary, in finite intensional models | formulas as typed terms of type $t$; propositions as sets of worlds |
| [`substructural_logic`](packages/substructural_logic/README.md) | sequent calculi with structured antecedents, the Lambek calculi, count invariance, and proofs as terms | $\mathbf{NL}$ with structural laws and postulates; residuated groupoids; the Curry-Howard translation |
| [`linear_logic`](packages/linear_logic/README.md) | first-order multiplicative intuitionistic linear logic and the translation of Lambek formulas into it | natural deduction and sequent search with unification; string positions as terms |

Each logic depends on `logic`. In addition, `higher_order_logic` and `substructural_logic` depend on `lambda_calculus`, and `linear_logic` depends on `substructural_logic`.

### Use a package

To use a published package in a project of your own, install Quivers with the `layers` extra and run `qvr add` with the name of the package from the directory that contains the project's `qvr.toml`. The commands below do this for `lambda_calculus`.

```sh
python -m pip install 'quivers[layers]>=0.90'
qvr add lambda_calculus
```

### Check the source

With Quivers 0.92.0 installed, run `qvr ci layout` and then `qvr ci source --member lambda_calculus`, substituting the name of the member to check. The source check links siblings by path and runs the tests in each literate module of that member. [Releases](#releases) describes the checks that run before publication.

## Releases

The versioning unit is the workspace release, which records a Git commit and the selected version of each member. Member versions are set in the members' `qvr.toml` files and the workspace version in `.github/qvr-ci.toml`, which gives 0.1.0 for the initial release. Lockfiles are not tracked. The [workspace changelog](CHANGELOG.md) records changes shared by the members, and each member's changelog records its own.

### Checks before a release

On pull requests and pushes to `main`, the layout job checks the member manifests, and the source job builds each member against its path-linked siblings and runs its literate checks on Linux and macOS. The setup action installs the released Quivers version that it names.

The members depend only on one another, so the source checks stage no other workspace. The release plan uses the published dependencies given in the member manifests.

### Publishing a GitHub release

1. Set each changed member's version and changelog, raise dependency
   minimums where required, and set the workspace version in
   `.github/qvr-ci.toml`.
2. Merge to `main` and wait for the layout job and the source job of every
   member to pass on the merge commit.
3. Tag that commit `vMAJOR.MINOR.PATCH` and publish a stable GitHub
   release. For the initial release, save the notes as `release-notes.md`
   and use these commands.

   ```sh
   git tag -a v0.1.0 -m "logics 0.1.0"
   git push origin v0.1.0
   gh release create v0.1.0 --verify-tag --title "logics 0.1.0" --notes-file release-notes.md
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

[Provenance claims](https://quivers.dev/reference/qvr/packages/#splits-and-merges) record which published packages the members derive from. A claim identifies published releases, so write it after the release has been verified. The sequent calculus of `substructural_logic` and the linear logic of `linear_logic` derive from `tlg`. The command below drafts that claim with `derive`, which also lists the symbols that must be paired or dropped by hand, and `qvr provenance publish FILE` publishes the completed draft.

```sh
qvr provenance derive --from @quivers.dev/tlg@0.3.0 \
  --to @quivers.dev/substructural_logic@0.1.0 --to @quivers.dev/linear_logic@0.1.0 \
  --draft tlg.json
```

## License

The workspace and each of its members are distributed under the MIT License, copyright Julian Grove and Aaron Steven White. See the [workspace license](LICENSE) and the `LICENSE` file of each member. The workspace includes no third-party material under other terms.
