# Changelog

The format follows [Keep a Changelog](https://keepachangelog.com/en/1.1.0/), and versions follow [Semantic Versioning](https://semver.org/spec/v2.0.0.html).

## [0.1.0] - 2027-01-01

### Added

- Add `logic`, which gathers `logic.judgments`, `logic.laws`, and `logic.models`.
- Add `logic.judgments`: the parts a logic may implement (`Language`, `Entailment`, `Verdicts`, `Decided`, `Contexts`, `Proofs`, `Search`) and `ListContexts`, which gives weakening and cut for contexts that are lists. `Verdicts` states as the law `exclusive` that no verdict both holds and is refuted, and a module is checked against the law where it is matched against the signature. With `VerdictStatus`, `ClassifiedVerdicts`, and `VerdictReaders`, a logic classifies each verdict as entailed, refuted, or undetermined, and `VerdictReaders` derives the `holds` and `refuted` predicates of `Verdicts` from that classification, so the two are exclusive.
- Add `logic.laws`: findings (`Finding`, `keep`, `clean`, `failed`) and checkers for reflexivity, monotonicity, and transitivity (`Laws`).
- Add `logic.models`: models and satisfaction with three outcomes (`Models`, `Satisfaction`, `ModelClass`), consequence over a finite class of models (`Consequence`), and checkers for agreement of search with checking and for soundness and completeness relative to given models (`SearchLaws`).
- Add `logic.translation`, which gathers `logic.translation.partial` and `logic.translation.laws`.
- Add `logic.translation.partial`: partial maps and their composition, translations of formulas and contexts and of proofs with their judgments, and composites of translations.
- Add `logic.translation.laws`: checkers for preservation and reflection of entailment (`EntailmentLaws`) and for preservation of proofs (`ProofLaws`).
- Add the worked example `logic.examples.failure_priority`, which tests that `keep` reports a later failed instance in place of an earlier undecided one.
