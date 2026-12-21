# Changelog

The format follows [Keep a Changelog](https://keepachangelog.com/en/1.1.0/), and versions follow [Semantic Versioning](https://semver.org/spec/v2.0.0.html).

## [0.1.0] - Unreleased

### Added

- Add `higher_order_logic.denotations`, which defines vocabularies of typed constants, finite intensional models with denotations for constants, connectives and quantifiers over entities, the evaluation of a simply typed lambda term to its denotation, and the check that a denotation fits a type.
- Add `higher_order_logic`, whose `Logic(V)` functor gives satisfaction of a judgment over the vocabulary `V` in one finite model, with no value for a judgment that contains a formula without one.
