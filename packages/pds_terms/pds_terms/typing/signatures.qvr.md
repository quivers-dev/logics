---
title: "Signatures as tables"
description: "Monomorphic signatures as lookup tables of constant names and types, with a handler that answers type inference from a table."
---

Inference in [`pds_terms.typing`](../typing.qvr.md) asks a signature for the type of
each constant through the effect `ConstantTypes`. Many signatures are
finite and monomorphic: a model of a fragment names its predicates and
individuals and gives each one type. This module represents such a signature
as data, a table from names to types, which a program can build from the
description of a model and extend. It also provides the handler that answers
inference from the table.

## Tables

A table lists names with their types and stands for a finite partial function
$\Sigma$ from names to types. Lookup returns the first entry for a name, so
adding an entry in front of a table computes the override $\Sigma[c \mapsto \tau]$,
which agrees with $\Sigma$ everywhere but at $c$. A name the table does not list is `UnknownConstant`, which makes
any term containing it untyped. Since the types in a table are
monomorphic, a lookup consumes no fresh type variables and returns the
fresh counter it was given.

```qvr
import pds_terms as M
import pds_terms.typing as Ty

#! A finite signature: names with monomorphic types, the first entry for a
#! name taking precedence.
export family PrimitiveTypes : Type
    constructor NoPrimitives : PrimitiveTypes
    constructor DefinePrimitive : String * Ty.SemType * PrimitiveTypes -> PrimitiveTypes

#! The type `table` assigns `name`, with the fresh counter unchanged, or
#! `UnknownConstant`.
export define lookup_primitive(table : PrimitiveTypes, name : String, fresh : Int) : Ty.ConstantType !{} =
    case table motive => Ty.ConstantType
        NoPrimitives =>
            return (Ty.UnknownConstant() : Ty.ConstantType)
        DefinePrimitive(candidate, ty, tail) =>
            if candidate == name then
                return (Ty.KnownConstant(ty, fresh) : Ty.ConstantType)
            else
                lookup_primitive(tail, name, fresh)
```

## Answering inference from a table

`tabulated` is a handler of `ConstantTypes` parameterized by a table. Run
`Ty.principal_type` under it to type a term in the table's signature.

```qvr
#! The signature given by `table`.
export handler tabulated for Ty.ConstantTypes : Ty.PrincipalType -> Ty.PrincipalType with (table : PrimitiveTypes) [coverage=total, forwards=none, implementation=authored]
    return result =>
        return result
    type_of(name : String, fresh : Int) resumes 1 =>
        let signature <- lookup_primitive(table, name, fresh)
        resume(signature)

#! The principal type of a closed term in the signature `table`.
export define table_type(table : PrimitiveTypes, term : M.Term) : Ty.PrincipalType !{} =
    handle Ty.constants with tabulated(table) in
        Ty.principal_type(term)
```

## Example

A model of an extensional fragment with one individual and one predicate:

```qvr
define fragment() : PrimitiveTypes !{} =
    let e = Ty.tcon("e")
    let predicate <- Ty.arrow(e, Ty.tcon("t"))
    return DefinePrimitive("jo", e, DefinePrimitive("sleeps", predicate, NoPrimitives))
```

```qvr example
let table = fragment()
let e = Ty.tcon("e")
expect lookup_primitive(table, "jo", 4) == Ty.KnownConstant(e, 4)
expect lookup_primitive(table, "walks", 4) == Ty.UnknownConstant()
expect table_type(table, M.binary("app", M.con("sleeps"), M.con("jo"))) == Ty.Principal(Ty.tcon("t"))
expect table_type(table, M.binary("app", M.con("walks"), M.con("jo"))) == Ty.NoType()
```

An entry in front of the table overrides the later one:

```qvr example
let table = fragment()
let shadowed = DefinePrimitive("jo", Ty.tcon("t"), table)
expect lookup_primitive(shadowed, "jo", 0) == Ty.KnownConstant(Ty.tcon("t"), 0)
```
