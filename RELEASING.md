# Releasing a version

A workspace release records its Git commit and the selected version of each
member. Set member versions in their `qvr.toml` files and the workspace
version in `.github/qvr-ci.toml`.

## What runs before a release?

On pull requests and pushes to `main`, the layout job checks the member
manifests. The source job builds each member against its path-linked
siblings and runs its literate checks on Linux and macOS. The setup action
names the released Quivers version.

The source checks stage the Grammars commit recorded in
`.github/qvr-ci.toml`. They also test `grammar_interpretation_checks`, a
private integration package outside the set of published workspace members.
The release plan uses the published dependencies in the member manifests.

## What happens when I publish a GitHub release?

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

## Which credential does GitHub need?

Set `QVR_ATPROTO_APP_PASSWORD` as a secret in the `package-index`
environment using a dedicated app password for `quivers.dev`. Configure the
environment to permit only version tags.
Only the publishing step receives the password. The Quivers reference
describes [package publication and
grants](https://quivers.dev/reference/qvr/packages/#publish-and-grant-a-name).

## How do I record where the packages come from?

[Provenance claims](https://quivers.dev/reference/qvr/packages/#splits-and-merges) record which published packages the members come from. They name published releases, so write them after the release is verified. The sequent calculus and the linear logic come from `tlg`. `derive` drafts the claim and lists the symbols that must be paired or dropped by hand, and `qvr provenance publish FILE` publishes the completed draft.

```sh
qvr provenance derive --from @quivers.dev/tlg@0.3.0 \
  --to @quivers.dev/substructural_logic@0.1.0 --to @quivers.dev/linear_logic@0.1.0 \
  --draft tlg.json
```
