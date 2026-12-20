---
title: "Unification of types"
description: "Types with inference variables, idempotent substitutions, and the most general unifier of two types with an occurs check."
---

Type inference for terms without annotations, in [`lambda_calculus.typing`](typing.qvr.md), reduces typing to
equations between types and solves them by unification. This module gives the types that inference works with and
their unification, over the types of [`lambda_calculus.syntax`](syntax.qvr.md).

A term with omitted annotations is typed by inference: each omitted binder, application and projection gets an
*inference variable* $?n$ for its unknown type, the typing rules give equations between types, and unification
([Robinson, 1965](https://doi.org/10.1145/321250.321253)) solves them. Inference variables are a separate constructor
of `Inferred`, the family of types during inference, so they are distinct from every type variable by construction.
A type variable of the context, the goal or a constant becomes `Rigid` and unifies only with itself or with an
inference variable.

A substitution binds inference variables to types and is kept *idempotent*: no bound variable occurs in any binding.
Applying it is a single recursion on the type. `extend` keeps it idempotent: the new binding $?n \mapsto A$ has $A$
already resolved and free of $?n$ (the occurs check), and $A$ replaces $?n$ in every earlier binding.

Unification is not structural. Each call either binds an inference variable, which lowers the number of unbound
inference variables, or recurses on the immediate parts of two resolved types, which lowers their size and binds
nothing; the pair (unbound variables, size) decreases lexicographically, so unification terminates.

The standard library's `std.syntax.types` unifies the simple types of `std.syntax.lambda`, whose unknowns are named
types of that syntax. The unknowns here are a separate family, numbered by where inference creates them, and the type
variables of a term are rigid constants that unify only with themselves, so the two cannot share one unifier. The
functions below recurse on the types they are given.

```qvr
import std.data as D
import lambda_calculus.syntax as S
open S

#! An inference variable: `Binder(n)` is the type of the n-th omitted binder
#! of a term in preorder; `Fresh(n)` is the n-th of the variables that
#! applications and projections introduce, numbered in the order inference
#! creates them.
export family Variable : Type deriving (Eq, Show)
    constructor Binder : Int -> Variable
    constructor Fresh : Int -> Variable

#! Types during inference.
export family Inferred : Type deriving (Eq, Show)
    constructor Fixed : String -> Inferred
    constructor Rigid : String -> Inferred
    constructor Meta : Variable -> Inferred
    constructor ArrowOf : Inferred * Inferred -> Inferred
    constructor ProductOf : Inferred * Inferred -> Inferred
    constructor UnitOf : Inferred

#! Why a term has no type, or not the type asked for.
export family Problem : Type
    constructor FreeVariable : Int -> Problem
    constructor UnknownConstant : String -> Problem
    constructor Clash : Inferred * Inferred -> Problem
    constructor Cyclic : Variable * Inferred -> Problem

#! An idempotent substitution of types for inference variables.
export family Solution : Type
    constructor Solved : D.List[Variable * Inferred] -> Solution

#! A type with its type variables made rigid.
export define lift(t : Lambda.Type) : Inferred !{} =
    case t
        Base(name) =>
            return Fixed(name)
        Var(name) =>
            return Rigid(name)
        Arrow(a, b) =>
            let x <- lift(a)
            let y <- lift(b)
            return ArrowOf(x, y)
        Product(a, b) =>
            let x <- lift(a)
            let y <- lift(b)
            return ProductOf(x, y)
        Unit =>
            return UnitOf

#! Equality of inference variables, for the standard library's lookups.
export define same_variable(a : Variable, b : Variable) : Bool !{} =
    return a == b

define bound(bindings : D.List[Variable * Inferred], n : Variable) : D.Option[Inferred] !{} =
    D.lookup[Variable, Inferred](same_variable, n, bindings)

#! Apply a substitution to a type.
export define resolve(s : Solution, t : Inferred) : Inferred !{} =
    case t
        Meta(n) =>
            let Solved(bindings) = s
            let found <- bound(bindings, n)
            case found
                D.Some(u) =>
                    return u
                D.None =>
                    return t
        ArrowOf(a, b) =>
            let x <- resolve(s, a)
            let y <- resolve(s, b)
            return ArrowOf(x, y)
        ProductOf(a, b) =>
            let x <- resolve(s, a)
            let y <- resolve(s, b)
            return ProductOf(x, y)
        _ =>
            return t

define occurs(n : Variable, t : Inferred) : Bool !{} =
    case t
        Meta(m) =>
            return m == n
        ArrowOf(a, b) =>
            let x <- occurs(n, a)
            let y <- occurs(n, b)
            return x || y
        ProductOf(a, b) =>
            let x <- occurs(n, a)
            let y <- occurs(n, b)
            return x || y
        _ =>
            return false

define replace(n : Variable, value : Inferred, t : Inferred) : Inferred !{} =
    case t
        Meta(m) =>
            if m == n then
                return value
            else
                return t
        ArrowOf(a, b) =>
            let x <- replace(n, value, a)
            let y <- replace(n, value, b)
            return ArrowOf(x, y)
        ProductOf(a, b) =>
            let x <- replace(n, value, a)
            let y <- replace(n, value, b)
            return ProductOf(x, y)
        _ =>
            return t

define extend(s : Solution, n : Variable, value : Inferred) : Solution !{} =
    let Solved(bindings) = s
    let updated <- D.List.map[Variable * Inferred, Variable * Inferred](substitute, bindings)
    return Solved(D.Cons((n, value), updated))
where
    define substitute(binding : Variable * Inferred) : Variable * Inferred !{} =
        let (m, t) = binding
        let u <- replace(n, value, t)
        return (m, u)

#! The most general extension of `s` that equates `a` and `b`.
export define unify(a : Inferred, b : Inferred, s : Solution) : D.Result[Problem, Solution] !{} =
    let x <- resolve(s, a)
    let y <- resolve(s, b)
    case (x, y)
        (Meta(m), Meta(n)) =>
            if m == n then
                return D.Ok(s)
            else
                let u <- extend(s, m, y)
                return D.Ok(u)
        (Meta(m), _) =>
            bind(m, y)
        (_, Meta(n)) =>
            bind(n, x)
        (Fixed(p), Fixed(q)) =>
            if p == q then
                return D.Ok(s)
            else
                return D.Err(Clash(x, y))
        (Rigid(p), Rigid(q)) =>
            if p == q then
                return D.Ok(s)
            else
                return D.Err(Clash(x, y))
        (UnitOf, UnitOf) =>
            return D.Ok(s)
        (ArrowOf(p, q), ArrowOf(r, t)) =>
            both(p, r, q, t)
        (ProductOf(p, q), ProductOf(r, t)) =>
            both(p, r, q, t)
        _ =>
            return D.Err(Clash(x, y))
where
    define bind(n : Variable, t : Inferred) : D.Result[Problem, Solution] !{} =
        let cyclic <- occurs(n, t)
        if cyclic then
            return D.Err(Cyclic(n, t))
        else
            let u <- extend(s, n, t)
            return D.Ok(u)
    define both(p : Inferred, r : Inferred, q : Inferred, t : Inferred) : D.Result[Problem, Solution] !{} =
        let first <- unify(p, r, s)
        case first
            D.Ok(u) =>
                unify(q, t, u)
            D.Err(e) =>
                return D.Err(e)
```

## Tests

A unifier makes the two types equal, which the property checks on pairs of generated types. The occurs check refuses
to bind a variable to a type that contains it, and two rigid type variables with different names clash.

```qvr
define equalizes(a : Inferred, b : Inferred) : Bool !{} =
    let found <- unify(a, b, Solved(D.Nil))
    case found
        D.Ok(s) =>
            let x <- resolve(s, a)
            let y <- resolve(s, b)
            return x == y
        D.Err(_) =>
            return true

property "a unifier makes the two types equal" [cases=500, seed=1, size=4] forall (a : Inferred, b : Inferred) =
    expect equalizes(a, b)

define refusals() : Bool !{} =
    let n = Meta(Binder(0))
    let cyclic <- unify(n, ArrowOf(n, Fixed("e")), Solved(D.Nil))
    let rigid <- unify(Rigid("u0"), Rigid("u1"), Solved(D.Nil))
    case (cyclic, rigid)
        (D.Err(Cyclic(_, _)), D.Err(Clash(_, _))) =>
            return true
        _ =>
            return false

define chained() : Bool !{} =
    let x = Meta(Binder(0))
    let y = Meta(Fresh(0))
    let found <- unify(ArrowOf(x, y), ArrowOf(y, Fixed("e")), Solved(D.Nil))
    case found
        D.Ok(s) =>
            let rx <- resolve(s, x)
            return rx == Fixed("e")
        D.Err(_) =>
            return false

test "the occurs check and rigid variables refuse" =
    expect refusals()

test "a solution is idempotent across a chain of bindings" =
    expect chained()
```
