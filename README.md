# Logics

Formal theories in linguistics, philosophy, and computer science use many logics, which differ in what counts as a formula, what a proof or a model is, and which steps of reasoning are allowed. This workspace provides several of them as [QVR](https://quivers.dev/reference/qvr/) packages. Each can be used alone, for instance to search for a proof in the Lambek calculus or to evaluate a formula in a finite model.

The packages share the signatures of `logic`, which describe the components a consumer can use across logics. A law checker can test reflexivity, monotonicity, or transitivity for the entailment relations that are expected to have them. A translation can likewise be checked for preservation of entailments and proofs.

## Getting started

Use Python 3.14 and Quivers 0.92.0 with its `layers` extra. In this checkout, `qvr ci layout` lists the members. The [Semantic consequence in two classical languages](examples/logic_models/src/logic_models.qvr.md) gives the expected result of its calculation.

## Packages

| Member | Purpose | Direct siblings |
| --- | --- | --- |
| [`logic`](packages/logic/README.md) | Separate signatures for formulas, entailment, proofs, search, and models, with checkers for structural laws, soundness, and completeness. | None |
| [`classical_logic`](packages/classical_logic/README.md) | Classical propositional logic and finite first-order semantics with equality. | `logic` |
| [`dynamic_logic`](packages/dynamic_logic/README.md) | Formulas as relations between assignments, letting an indefinite bind a later pronoun, with entailment as consequence over finite models. | `logic` |
| [`lambda_calculus`](packages/lambda_calculus/README.md) | Checks Church terms, infers principal types for Curry terms, normalizes, and searches for proofs, reading types as intuitionistic formulas. | `logic` |
| [`higher_order_logic`](packages/higher_order_logic/README.md) | Evaluates simply typed lambda terms in finite intensional models, with propositions as sets of worlds and entailment over classes of models. | `logic`, `lambda_calculus` |
| [`many_valued_logic`](packages/many_valued_logic/README.md) | K3, LP, ST, TS, and Bochvar logic, each built from a truth-value algebra and premise and conclusion standards by one functor. | `logic` |
| [`substructural_logic`](packages/substructural_logic/README.md) | The signature a language of formulas supplies, with a view of each formula's root connective, so sequent calculi stay generic. | `logic`, `lambda_calculus` |
| [`linear_logic`](packages/linear_logic/README.md) | Terms and formulas of MILL1, where predicates take string positions as arguments, and a check that free variables are in scope. | `logic`, `substructural_logic` |

## Examples

- [Semantic consequence in two classical languages](examples/logic_models/src/logic_models.qvr.md) uses `examples/logic_models`. Run `qvr ci source --member logic_models` to check the client.

## Development

Run `qvr ci layout` at the workspace root and `qvr ci source --member MEMBER` for each member and registered application. The source check stages sibling dependencies by path and runs the literate examples. Reusable libraries resolve their dependencies afresh.

### Packages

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

Install Quivers with the `layers` extra, then run `qvr add` with the name of a package from the directory that contains your project's `qvr.toml`.

```sh
python -m pip install 'quivers[layers]>=0.90'
qvr add lambda_calculus
```

### Check the source

With Quivers 0.92.0 installed, run `qvr ci layout`, then run
`qvr ci source --member lambda_calculus` or substitute another member name.
The source check links siblings by path and runs the examples in each
literate module.

[Releasing](README.md) describes the publication checks.

## Releases

A workspace release records its Git commit and the selected version of each
member. Set member versions in their `qvr.toml` files and the workspace
version in `.github/qvr-ci.toml`.

### What runs before a release?

On pull requests and pushes to `main`, the layout job checks the member
manifests. The source job builds each member against its path-linked
siblings and runs its literate checks on Linux and macOS. The setup action
names the released Quivers version.

The members depend only on one another, so the source checks stage no other
workspace. The release plan uses the published dependencies in the member
manifests.

### What happens when I publish a GitHub release?

1. Set each changed member's version and changelog, raise dependency
   minimums where required, and set the workspace version in
   `.github/qvr-ci.toml`.
2. Merge to `main` and wait for the layout job and every member's source job
   to pass on the merge commit.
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

A publication resumed after an interruption reuses records that already
match the plan's source and versions.

### Which credential does GitHub need?

Set `QVR_ATPROTO_APP_PASSWORD` as a secret in the `package-index`
environment using a dedicated app password for `quivers.dev`. Configure the
environment to permit only version tags.
Only the publishing step receives the password. The Quivers reference
describes [package publication and
grants](https://quivers.dev/reference/qvr/packages/#publish-and-grant-a-name).

### How do I record where the packages come from?

[Provenance claims](https://quivers.dev/reference/qvr/packages/#splits-and-merges) record which published packages the members come from. They name published releases, so write them after the release is verified. The sequent calculus and the linear logic come from `tlg`. `derive` drafts the claim and lists the symbols that must be paired or dropped by hand, and `qvr provenance publish FILE` publishes the completed draft.

```sh
qvr provenance derive --from @quivers.dev/tlg@0.3.0 \
  --to @quivers.dev/substructural_logic@0.1.0 --to @quivers.dev/linear_logic@0.1.0 \
  --draft tlg.json
```

See the [workspace changelog](CHANGELOG.md) for changes shared by its members.

## License

[Workspace license](LICENSE). Member READMEs identify their applicable licenses.
