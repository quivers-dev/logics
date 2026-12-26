# Changelog

The format follows [Keep a Changelog](https://keepachangelog.com/en/1.1.0/), and versions follow [Semantic Versioning](https://semver.org/spec/v2.0.0.html).

## [0.1.0] - Unreleased

### Added

- Add `substructural_logic`, which defines the shapes of formulas and the `Formulas` signature that a language of formulas implements.
- Add `substructural_logic.sequents`, which defines cut-free sequent calculi with structured antecedents, structural laws and postulates, proof search, and a certificate checker that does not use search and reports where a certificate fails.
- Add `substructural_logic.formulas`, which declares the multimodal Lambek formulas, modes and directions in a module without deductions.
- Add `substructural_logic.calculi`, which states the multimodal Lambek calculi NL, L, NLP, LP and NL◇ as deductions over shared rule signatures, with the structural laws of `algebra` through views and the modes as facts, and a generic `verdict`.
- Add `substructural_logic.lambek`, which tests the rules of the calculi of `calculi` on contrasting sequents and with certificates written by hand.
- Add `substructural_logic.lambek_logics`, which presents NL and L as logics over the deductions of `calculi`, with powerset groupoid models.
- Add `substructural_logic.sequent_logics`, which presents NL and L as logics over the sequent calculi of `sequents`.
- Add `substructural_logic.count`, which computes count invariance and screens the search of any calculus of `substructural_logic.calculi` that declares it conserves its hypotheses.
- Add `substructural_logic.curry_howard`, which reads certificates as typed lambda terms.
- Add `substructural_logic.algebra`, which checks finite models of the structural laws, residuation and unary adjunction.

## Lineage

- Unreleased. Split, with the derivation pending and no record published. `substructural_logic.sequents`, `substructural_logic.count`, and `substructural_logic.curry_howard` descend from `@quivers.dev/tlg` 0.3.0, the last release of `tlg` before the split, and `substructural_logic` 0.1.0 is the first resulting release. `tlg` continues as a package, so the split is partial.
