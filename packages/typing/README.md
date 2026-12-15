# Typing

A hand-written lexicon can assign a meaning that no derivation can use, and
a composed meaning can be ill formed in ways that only show up as an
unexpected reading. `typing` infers the types of the lambda terms of
[`meaning`](https://github.com/quivers-dev/semantics/tree/main/packages/meaning)
in [QVR](https://quivers.dev/reference/qvr/): principal types by
unification, with the types of constants supplied by a signature, type
reduction for theories that record context in types, and equality of types
up to renaming.

Each module is a [literate
program](https://quivers.dev/reference/qvr/literate-modules/) whose examples
`qvr test` checks.

## Add to a QVR project

Install Quivers with the `layers` extra using Python 3.14 or later, and run
`qvr add` from the directory containing your project's `qvr.toml`.

```sh
python -m pip install 'quivers[layers]>=0.90'
qvr add typing
```

## What the package provides

| Module | Provides | Mathematical content |
|---|---|---|
| [`typing`](typing.qvr.md) | `SemType`, the `ConstantTypes` signature effect, `principal_type`, `principal_open_type`, `principal_type_lazy` | principal types of the simply typed lambda calculus with pairs and a monad; Robinson unification |
| [`typing.reduction`](typing/reduction.qvr.md) | named constructors and stack frames, `pop_ty`, `reduce_type`, `alpha_eq`, `ty_eq` | type-level rewriting; equality up to a bijective renaming of variables |
| [`typing.signatures`](typing/signatures.qvr.md) | `PrimitiveTypes` tables and the `tabulated` handler | finite monomorphic signatures |

## Typing a term

Write a handler of `typing.ConstantTypes` that gives the type of each
constant, or build a `typing.signatures.PrimitiveTypes` table and use
`typing.signatures.table_type`. Run `typing.principal_type` under the
handler for a closed term, or `typing.principal_open_type` to let free
variables take the types the term requires of them. The [root
module](typing.qvr.md#examples) types an extensional fragment with a
polymorphic identity.

[MIT license](LICENSE) · [References](REFERENCES.md) · [Changelog](CHANGELOG.md)
