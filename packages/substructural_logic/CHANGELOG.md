# Changelog

The format follows [Keep a Changelog](https://keepachangelog.com/en/1.1.0/), and versions follow [Semantic Versioning](https://semver.org/spec/v2.0.0.html).

## [0.1.0] - 2027-01-01

### Added

- Add `substructural_logic`, which defines the shapes of formulas and the `Formulas` signature that a language of formulas implements.
- Add `substructural_logic.sequents`, which re-exports `substructural_logic.sequents.calculus` and `substructural_logic.sequents.search`.
- Add `substructural_logic.sequents.calculus`, whose functor `Sequents` defines cut-free sequent calculi with structured antecedents, structural laws and postulates, and a certificate checker that does not use search and reports where a certificate fails.
- Add `substructural_logic.sequents.search`, whose functor `SequentSearch` states proof search as a deduction whose contraction budget applies to each branch of a proof, with `search`, `bounded_search`, and `prove`.
- Add `substructural_logic.formulas`, which declares the multimodal Lambek formulas, modes and directions in a module without deductions.
- Add `substructural_logic.calculi`, which states the multimodal Lambek calculi NL, L, NLP, LP and NL◇ as deductions over shared rule signatures, with the structural equations of `algebra`, both unit equations among them, through views and the modes as facts, and a generic `verdict`.
- Add `substructural_logic.lambek`, which tests the rules of the calculi of `calculi` on contrasting sequents and with certificates written by hand.
- Add `substructural_logic.lambek_logics`, whose functor `Logic` presents NL and L as logics over the deductions of `calculi`, with powerset groupoid models.
- Add `substructural_logic.sequent_logics`, which presents NL and L as logics over the sequent calculi of `sequents`, with `Calc` for the calculi over the Lambek formulas and `Find` for their search.
- Add `substructural_logic.count`, which computes the count of an atom in a formula and screens the search of any calculus of `substructural_logic.calculi` that extends the signature `Conserving`. The signature checks, where a calculus is composed, that its rules and structural equations preserve counts.
- Add `substructural_logic.curry_howard`, which reads certificates as typed lambda terms.
- Add `substructural_logic.algebra`, which checks finite models of the structural laws, residuation and unary adjunction.
- Add the worked example `substructural_logic.examples.lambek_equality`, which tests that equality of Lambek formulas distinguishes the left division from the right division of the same atoms.

## Lineage

- Unreleased. Split, with the derivation pending and no record published. `substructural_logic.sequents`, `substructural_logic.count`, and `substructural_logic.curry_howard` descend from `@quivers.dev/grammars/tlg` 0.3.0, the last release of `tlg` before the split, and `substructural_logic` 0.1.0 is the first resulting release. `tlg` continues as a package, so the split is partial.
