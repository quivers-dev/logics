# Changelog

The format follows [Keep a Changelog](https://keepachangelog.com/en/1.1.0/), and versions follow [Semantic Versioning](https://semver.org/spec/v2.0.0.html).

## [0.1.0] - 2027-01-01

### Added

- Add `many_valued_logic`, which re-exports `many_valued_logic.mixed` and `many_valued_logic.kleene` and compares the five logics.
- Add `many_valued_logic.mixed`, which defines finite value sets, algebras of truth values whose signature takes the laws of a bounded De Morgan algebra through a view, designation standards, propositional formulas with a constant for each value, valuations, and the functor `Mixed` for mixed consequence.
- Add `many_valued_logic.kleene`, which defines the three Kleene values, the strong and weak Kleene operations, the strict and tolerant standards, and the logics K3, LP, ST, TS, and Bochvar's logic.
- Add `many_valued_logic.propositions`, which represents partial propositions over finitely many worlds as masks of definedness and truth, lifts the strong and weak Kleene connectives world by world, and gives the denotations of formulas in models over those worlds.
- Add `many_valued_logic.algebra`, with finite models of the laws common to both Kleene tables and of the stronger laws of the strong tables.
- Add the worked example `many_valued_logic.examples.kleene_conjunction`, which tests that the conjunction of false with undefined is false in the strong Kleene table and undefined in the weak one.
