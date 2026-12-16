# Changelog

## 0.1.0

- Add `typing`: semantic types built from variables, constants, and type application; signatures passed through the `ConstantTypes` effect; principal type inference for closed and open terms of `meaning`, with an eager and a lazily substituting unifier.
- Add `typing.reduction`: named type constructors and stack frames, the pop rule, outermost type reduction with a root step defined by the client, and equality of types up to renaming of variables.
- Add `typing.signatures`: finite signatures as tables and the handler `tabulated` that answers inference from one.
