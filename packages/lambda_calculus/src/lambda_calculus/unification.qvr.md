---
title: "Unification of types"
description: "Types with inference variables, idempotent substitutions, and the most general unifier of two types with an occurs check."
---

Type inference must find an assignment of types to unknowns that makes two partly known types equal. Type inference for terms with omitted annotations, in [`lambda_calculus.typing`](typing.qvr.md), gives each unknown type an *inference variable* $?n$, reads equations between types off the typing rules, and solves them by unification in the sense of [Robinson (1965)](https://doi.org/10.1145/321250.321253). This module defines the types that inference works with, substitutions for inference variables and the unifier, over the types of [`lambda_calculus.syntax`](syntax.qvr.md).

`Inferred` is the family of types during inference. It has one constructor for each type former and a further constructor, `Meta`, for an inference variable. Since `Meta` is a constructor of its own, an inference variable is distinct from every type variable by construction. `lift` embeds a type of the syntax, sending a base type to `Fixed` and a type variable to `Rigid`, and a `Rigid` variable unifies only with itself or with an inference variable. An inference variable is either `Binder(n)`, the type of the $n$-th omitted binder of a term in preorder, or `Fresh(n)`, the $n$-th of the variables that inference introduces at applications and projections.

A `Solution` is a substitution that binds inference variables to types, and it is kept *idempotent*: no bound variable occurs in any binding. `resolve` can thus apply it in a single recursion on the type. The unexported `extend` preserves idempotence when it adds a binding $?n \mapsto A$, since its callers pass an $A$ that is already resolved and free of $?n$ (the occurs check), and it replaces $?n$ by $A$ in every earlier binding.

`unify(a, b, s)` returns an extension of `s` under which `a` and `b` resolve to the same type, or a `Problem`. `Clash(A, B)` reports two resolved types whose outermost constructors or names differ, and `Cyclic(n, A)` reports that $?n$ would be bound to a type $A$ that contains it. The other two constructors of `Problem`, `FreeVariable` and `UnknownConstant`, are returned by inference and never by `unify`. The algorithm is the standard one for first-order terms, whose result is a most general unifier. The tests below check that the result unifies, and they do not check that it is most general.

Unification is not a structural recursion, since the second recursive call on a pair of arrows or of products runs under the substitution that the first call returns. Each call either binds an inference variable, which lowers the number of unbound inference variables, or recurses on the immediate parts of two resolved types, which lowers their size and binds nothing. The pair of the number of unbound variables and the size thus decreases lexicographically, and so unification terminates.

The standard library's `std.syntax.types` unifies the simple types of `std.syntax.lambda`, whose unknowns are named types of that syntax. The unknowns here are a separate family, numbered by where inference creates them, and the type variables of a term are rigid constants that unify only with themselves. The two thus cannot share one unifier, and the functions below are recursions on `Inferred`.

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
export family Inferred : Type deriving (Eq, Show, Fold)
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
    Lambda.Type.fold[Inferred](fixed, rigid, arrow, product, unit_of, t)
where
    define fixed(name : String) : Inferred !{} =
        return Fixed(name)
    define rigid(name : String) : Inferred !{} =
        return Rigid(name)
    define arrow(x : Inferred, y : Inferred) : Inferred !{} =
        return ArrowOf(x, y)
    define product(x : Inferred, y : Inferred) : Inferred !{} =
        return ProductOf(x, y)
    define unit_of() : Inferred !{} =
        return UnitOf

#! Equality of inference variables, for the standard library's lookups.
export define same_variable(a : Variable, b : Variable) : Bool !{} =
    return a == b

define bound(bindings : D.List[Variable * Inferred], n : Variable) : D.Option[Inferred] !{} =
    D.lookup[Variable, Inferred](same_variable, n, bindings)

#! Apply a substitution to a type.
export define resolve(s : Solution, t : Inferred) : Inferred !{} =
    Inferred.fold[Inferred](fixed, rigid, meta, arrow, product, unit_of, t)
where
    define fixed(name : String) : Inferred !{} =
        return Fixed(name)
    define rigid(name : String) : Inferred !{} =
        return Rigid(name)
    define meta(n : Variable) : Inferred !{} =
        let Solved(bindings) = s
        let found <- bound(bindings, n)
        case found
            D.Some(u) =>
                return u
            D.None =>
                return Meta(n)
    define arrow(x : Inferred, y : Inferred) : Inferred !{} =
        return ArrowOf(x, y)
    define product(x : Inferred, y : Inferred) : Inferred !{} =
        return ProductOf(x, y)
    define unit_of() : Inferred !{} =
        return UnitOf

define occurs(n : Variable, t : Inferred) : Bool !{} =
    Inferred.fold[Bool](no, no, here, either, either, nothing, t)
where
    define no(name : String) : Bool !{} =
        return false
    define here(m : Variable) : Bool !{} =
        return m == n
    define either(x : Bool, y : Bool) : Bool !{} =
        return x || y
    define nothing() : Bool !{} =
        return false

define replace(n : Variable, value : Inferred, t : Inferred) : Inferred !{} =
    Inferred.fold[Inferred](fixed, rigid, meta, arrow, product, unit_of, t)
where
    define fixed(name : String) : Inferred !{} =
        return Fixed(name)
    define rigid(name : String) : Inferred !{} =
        return Rigid(name)
    define meta(m : Variable) : Inferred !{} =
        if m == n then
            return value
        else
            return Meta(m)
    define arrow(x : Inferred, y : Inferred) : Inferred !{} =
        return ArrowOf(x, y)
    define product(x : Inferred, y : Inferred) : Inferred !{} =
        return ProductOf(x, y)
    define unit_of() : Inferred !{} =
        return UnitOf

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

The property checks, on 500 generated pairs of types, that whenever `unify` succeeds from the empty substitution the two types resolve to equal types. A generated pair that does not unify passes without further check, so the property bears on the unifiable pairs among those generated.

The first test checks each refusal on one instance: binding $?0$ to $?0 \to e$ is `Cyclic`, and the rigid variables `u0` and `u1` give a `Clash`. The second test unifies $?x \to ?y$ with $?y \to e$ and checks that $?x$ resolves to $e$. This requires the later binding of $?y$ to have been substituted into the earlier binding of $?x$, which is what idempotence demands of a chain of bindings.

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

# ?1000 → ?1000 × b against a → ?1001, where the generated a and b number
# their variables below 1000: the unifier binds ?1000 to a and ?1001 to a × b.
define solves_by_construction(a : Inferred, b : Inferred) : Bool !{} =
    let x = Meta(Fresh(1000))
    let y = Meta(Fresh(1001))
    let left = ArrowOf(x, ProductOf(x, b))
    let right = ArrowOf(a, y)
    let found <- unify(left, right, Solved(D.Nil))
    case found
        D.Ok(s) =>
            let rx <- resolve(s, x)
            let ry <- resolve(s, y)
            let l <- resolve(s, left)
            let r <- resolve(s, right)
            return rx == a && ry == ProductOf(a, b) && l == r
        D.Err(_) =>
            return false

property "a unifier binds fresh variables to the parts they face" [cases=500, seed=2, size=4] forall (a : Inferred, b : Inferred) =
    expect solves_by_construction(a, b)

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
