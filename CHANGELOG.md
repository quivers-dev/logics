# Changelog

All notable changes to this workspace are recorded here. The format follows [Keep a Changelog](https://keepachangelog.com/en/1.1.0/), and each package keeps its own changelog under [Semantic Versioning](https://semver.org/spec/v2.0.0.html).

## [Unreleased]

## [0.1.0] - 2027-01-01

### Added

- Add the workspace, with eight packages under `packages/`: [`logic`](packages/logic/CHANGELOG.md), [`classical_logic`](packages/classical_logic/CHANGELOG.md), [`dynamic_logic`](packages/dynamic_logic/CHANGELOG.md), [`lambda_calculus`](packages/lambda_calculus/CHANGELOG.md), [`higher_order_logic`](packages/higher_order_logic/CHANGELOG.md), [`many_valued_logic`](packages/many_valued_logic/CHANGELOG.md), [`substructural_logic`](packages/substructural_logic/CHANGELOG.md), and [`linear_logic`](packages/linear_logic/CHANGELOG.md), each at version 0.1.0. The external client `logic_models` under `examples/` is not published.
- Add the host check `checks/test_layout.py`, which compares the Quivers version in each README's install commands with the member manifests and checks changelog headings.

## Lineage

- Unreleased. Split, with the derivation pending and no record published. The members [`substructural_logic`](packages/substructural_logic/CHANGELOG.md#lineage) and [`linear_logic`](packages/linear_logic/CHANGELOG.md#lineage) take modules from `@quivers.dev/grammars/tlg` 0.3.0, which belongs to no workspace release. `tlg` is not a member of this workspace.
