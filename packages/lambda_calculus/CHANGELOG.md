# Changelog

## 0.1.0

- Add `lambda_calculus`: lambda terms with de Bruijn indices, named constants, exact rationals, and an open set of operators; views, equality, shifting, substitution, and instantiation; structural normalization with and without the extensional laws; and the `Delta` effect through which a client adds reductions of its constants.
- Add `lambda_calculus.state`: the unit of the state-passing probability monad and `join`, which combines the meanings of two constituents by a closed combinator and threads the state from left to right.
- Add `lambda_calculus.reductions`: reductions of rational arithmetic, connectives, conditionals, degree maxima, Bernoulli and Normal laws, mixtures, conditioning, probabilities, and record fields, with the handler `primitive_rules` and `normalize_primitives`.
- Add `lambda_calculus.typing`: semantic types built from variables, constants, and type application; signatures passed through the `ConstantTypes` effect; principal type inference for closed and open terms, with an eager and a lazily substituting unifier.
- Add `lambda_calculus.typing.reduction`: named type constructors and stack frames, the pop rule, outermost type reduction with a root step defined by the client, and equality of types up to renaming of variables.
- Add `lambda_calculus.typing.signatures`: finite signatures as tables and the handler `tabulated` that answers inference from one.
- Add `lambda_calculus.translation`: translation to and from standard QVR lambda terms, with types for constants given by the caller.
