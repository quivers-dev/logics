# Changelog

## Unreleased

- Add an exclusive verdict classification and an adapter to the existing verdict predicates.

## 0.1.0

- Add `logic`, which gathers `logic.judgments`, `logic.laws` and `logic.models`.
- Add `logic.judgments`: the parts a logic may supply (`Language`, `Entailment`, `Verdicts`, `Contexts`, `Proofs`, `Search`) and list contexts with weakening and cut.
- Add `logic.laws`: findings and checkers for exclusive verdicts, reflexivity, monotonicity and transitivity.
- Add `logic.models`: models and satisfaction with three outcomes (`Models`, `Satisfaction`, `ModelClass`), consequence over a finite class of models, and checkers for agreement of search with checking, soundness and completeness.
- Add `logic.translation`, which gathers `logic.translation.partial` and `logic.translation.laws`.
- Add `logic.translation.partial`: partial maps and their composition, translations of formulas and contexts and of proofs with their judgments, and composites of translations.
- Add `logic.translation.laws`: checkers for preservation and reflection of entailment and preservation of proofs.
