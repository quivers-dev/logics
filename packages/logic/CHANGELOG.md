# Changelog

The format follows [Keep a Changelog](https://keepachangelog.com/en/1.1.0/), and versions follow [Semantic Versioning](https://semver.org/spec/v2.0.0.html).

## [0.1.0] - Unreleased

### Added

- Add `VerdictStatus`, `ClassifiedVerdicts`, and `VerdictReaders` to `logic.judgments`. A logic classifies each verdict as entailed, refuted, or undetermined, and `VerdictReaders` derives the `holds` and `refuted` predicates of `Verdicts` from that classification, so the two are exclusive.
- Add `logic`, which gathers `logic.judgments`, `logic.laws`, and `logic.models`.
- Add `logic.judgments`: the parts a logic may supply (`Language`, `Entailment`, `Verdicts`, `Decided`, `Contexts`, `Proofs`, `Search`) and `ListContexts`, which gives weakening and cut for contexts that are lists.
- Add `logic.laws`: findings (`Finding`, `keep`, `clean`, `failed`) and checkers for exclusive verdicts (`VerdictLaws`) and for reflexivity, monotonicity, and transitivity (`Laws`).
- Add `logic.models`: models and satisfaction with three outcomes (`Models`, `Satisfaction`, `ModelClass`), consequence over a finite class of models (`Consequence`), and checkers for agreement of search with checking and for soundness and completeness relative to given models (`SearchLaws`).
- Add `logic.translation`, which gathers `logic.translation.partial` and `logic.translation.laws`.
- Add `logic.translation.partial`: partial maps and their composition, translations of formulas and contexts and of proofs with their judgments, and composites of translations.
- Add `logic.translation.laws`: checkers for preservation and reflection of entailment (`EntailmentLaws`) and for preservation of proofs (`ProofLaws`).
