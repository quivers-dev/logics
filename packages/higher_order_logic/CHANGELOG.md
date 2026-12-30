# Changelog

The format follows [Keep a Changelog](https://keepachangelog.com/en/1.1.0/), and versions follow [Semantic Versioning](https://semver.org/spec/v2.0.0.html).

## [0.1.0] - 2026-12-30

### Added

- Add `higher_order_logic.models`, which defines vocabularies of typed constants and finite intensional models with denotations for constants, connectives, and quantifiers over entities.
- Add `higher_order_logic.denotations`, which exports `higher_order_logic.models` and defines the evaluation of a simply typed lambda term to its denotation and the check that a denotation fits a type. `pointwise` refuses propositions of different lengths with `WrongLength`.
- Add `higher_order_logic`, whose `Logic(V)` functor gives satisfaction of a judgment over the vocabulary `V` in one finite model, with no value for a judgment that contains a formula without one.
- Add the worked example `higher_order_logic.examples.worldwise_conjunction`, which tests that `pointwise` conjoins two propositions that are true at different worlds into one that is false at both.
