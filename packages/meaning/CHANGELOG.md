# Changelog

## 0.1.0

- Add `meaning`: lambda terms with de Bruijn indices, named constants, exact rationals, and an open set of operators; views, equality, shifting, substitution, and instantiation; structural normalization with and without the extensional laws; and the `Delta` effect through which a client adds reductions of its constants.
- Add `meaning.state`: the unit of the state-passing probability monad and `join`, which combines the meanings of two constituents by a closed combinator and threads the state from left to right.
- Add `meaning.reductions`: reductions of rational arithmetic, connectives, conditionals, degree maxima, Bernoulli and Normal laws, mixtures, conditioning, probabilities, and record fields, with the handler `primitive_rules` and `normalize_primitives`.
