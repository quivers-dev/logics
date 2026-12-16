# Changelog

## 0.1.0

- Add `composition`: the application and composition combinators as terms of `meaning`, term-level raising and composition, and `combine`, which joins two state-passing meanings and counts forward and backward steps.
- Add `composition.weights`: the log weight of a derivation from its forward and backward step counts.
- Add `composition.types`: the semantic type of a `categorial` category, with atoms typed by a function.
- Add `categorial_semantics.interpretation`: a shared semantic compiler for any grammar whose interpretation produces a categorial sign.
