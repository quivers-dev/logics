# Changelog

The format follows [Keep a Changelog](https://keepachangelog.com/en/1.1.0/), and versions follow [Semantic Versioning](https://semver.org/spec/v2.0.0.html).

## [0.1.0] - Unreleased

### Added

- Add `dynamic_logic.semantics`, which defines the formulas of dynamic predicate logic as the syntax `Dynamic`, with argument lists as the sort `Vars`, and its finite models, and computes the relation between assignments that each formula denotes. `outputs`, `continue_all`, `every_continues` and `sequence` return a `D.Result` and report an uninterpreted predicate, a wrong arity, an entity outside the domain or an unassigned variable as a `Problem`. `outputs`, `continue_all`, `every_continues` and `sequence` return a `D.Result` and report an uninterpreted predicate, a wrong arity, an entity outside the domain or an unassigned variable as a `Problem`.
- Add `dynamic_logic`, whose `DPL` module gives dynamic satisfaction of a judgment in one model, with no value where the model does not interpret a predicate at the arity used or lists a tuple with an entity outside its domain, and which supports dynamic entailment over a finite class of models through `logic.Consequence`.
