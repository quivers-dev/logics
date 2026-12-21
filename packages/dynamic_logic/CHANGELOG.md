# Changelog

The format follows [Keep a Changelog](https://keepachangelog.com/en/1.1.0/), and versions follow [Semantic Versioning](https://semver.org/spec/v2.0.0.html).

## [0.1.0] - Unreleased

### Added

- Add `dynamic_logic.semantics`, which defines the formulas and finite models of dynamic predicate logic and computes the relation between assignments that each formula denotes.
- Add `dynamic_logic`, whose `DPL` module gives dynamic satisfaction of a judgment in one model, with no value where the model does not interpret a predicate at the arity used, and which supports dynamic entailment over a finite class of models through `logic.Consequence`.
