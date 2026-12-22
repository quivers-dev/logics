---
title: "Terms and types of the simply typed lambda calculus"
description: "Types with base types and rigid type variables, terms with annotated or bare binders, the beta and projection rules as oriented equations, and erasure of annotations."
---

A checker reads the type of each bound variable from its binder, while an inference procedure has to find that type, and one syntax should serve both. A term may carry the type of each bound variable on its binder, as in Church's formulation, or leave it out, as in Curry's. This module declares a single syntax, `Lambda`, in which a binder carries an annotation that is either given or omitted, so that both kinds of term are terms of that syntax. The other modules of [`lambda_calculus`](../lambda_calculus.qvr.md) are stated over it.

## Types and terms

The types are built from named base types $b$ and named type variables $\alpha$ by the arrow, the product and the unit type:

$$
A, B ::= b \mid \alpha \mid A \to B \mid A \times B \mid \mathbf{1}.
$$

A type variable is *rigid*: it stands for an unknown fixed type, and so a term has type $\alpha \to \alpha$ only if it has that type whatever $\alpha$ is. No operation in the package instantiates a type variable.

The terms are variables, named constants $c$, abstractions with or without an annotation, applications, pairs, the two projections and the element $\star$ of the unit type:

$$
M, N ::= x \mid c \mid \lambda x{:}A.\, M \mid \lambda x.\, M \mid M\, N \mid \langle M, N \rangle \mid \pi_1 M \mid \pi_2 M \mid \star.
$$

Variables are de Bruijn indices, and the annotation of a binder is `Given(A)` or `Omitted`. From the declaration the compiler generates capture-avoiding substitution and equality on terms and on types (`Lambda.Term.eq` and `Lambda.Type.eq`).

The declaration also states the three contractions of a redex as oriented equations:

$$
(\lambda x.\, M)\, N \to M[N/x], \qquad \pi_1 \langle M, N \rangle \to M, \qquad \pi_2 \langle M, N \rangle \to N.
$$

From these the compiler generates `Lambda.Term.step`, which contracts the leftmost outermost redex, and `Lambda.Term.normalize`, which repeats that step until no redex remains. The `beta` equation matches a binder with any annotation, so reduction ignores annotations.

The orientation is a choice made in the declaration, and the compiler cannot prove that the oriented equations terminate, since `beta` substitutes a term into a scope. They do not terminate on every term: $\Omega = (\lambda x.\, x\, x)\, (\lambda x.\, x\, x)$ steps to itself. The declaration thus records termination as an assumption, and [`lambda_calculus.reduction`](reduction.qvr.md) calls `normalize` only on terms that have a type, which are strongly normalizing, and bounds the number of steps on any other term. The three rules are left-linear and have no critical pairs, so reduction is confluent on every term, typed or not.

The declaration below gives the sorts, the constructors and the oriented equations.

```qvr
import std.data as D

export syntax Lambda
    sorts
        Term : object
        Type : object
        Annotation : object
        Name : data
    constructors
        Base : Name -> Type
        Var : Name -> Type
        Arrow : Type, Type -> Type
        Product : Type, Type -> Type
        Unit : -> Type
        Given : Type -> Annotation
        Omitted : -> Annotation
        Const : Name -> Term
        Lam : (a : Annotation), (x : Term : a).Term -> Term
        App : Term, Term -> Term
        Pair : Term, Term -> Term
        Fst : Term -> Term
        Snd : Term -> Term
        Star : -> Term
    equations [strategy=outermost]
        beta : App(Lam(A, x. M[x]), N) ~> M[N]
        first : Fst(Pair(P, Q)) ~> P
        second : Snd(Pair(P, Q)) ~> Q
        assume terminating

deriving (Fold) for Lambda.Type
deriving (Fold) for Lambda.Term
```

## Constants

A term may use named constants. A module of signature `Constants` returns the type of each constant it lists and `None` for any other name, in the manner of a signature of the typed lambda calculus. A type variable in the type of a constant is rigid, like any other. `NoConstants` lists no constant, so every `Const` term is untyped under it.

```qvr
#! The types of the constants a term may use.
export signature Constants
    define constant_type(name : String) : D.Option[Lambda.Type] !{}

#! A signature with no constants.
export module NoConstants : Constants
    export define constant_type(name : String) : D.Option[Lambda.Type] !{} =
        return D.None
```

## Annotations

`erase` replaces every annotation with `Omitted` and changes nothing else. `annotated` holds of a term when every binder is `Given`, and `plain` holds when every binder is `Omitted`. A term with no binder thus satisfies both, and a term with binders of both kinds satisfies neither. All three are derived folds of the term, and the two predicates share the unexported `binders`.

```qvr
#! Remove every binder annotation.
export define erase(t : Lambda.Term) : Lambda.Term !{} =
    Lambda.Term.fold[Lambda.Term](constant, abstraction, application, pair, first, second, star, variable, t)
where
    define constant(name : String) : Lambda.Term !{} =
        return Const(name)
    define abstraction(a : Lambda.Annotation, body : Lambda.Term) : Lambda.Term !{} =
        return Lam(Omitted, body)
    define application(f : Lambda.Term, x : Lambda.Term) : Lambda.Term !{} =
        return App(f, x)
    define pair(x : Lambda.Term, y : Lambda.Term) : Lambda.Term !{} =
        return Pair(x, y)
    define first(p : Lambda.Term) : Lambda.Term !{} =
        return Fst(p)
    define second(p : Lambda.Term) : Lambda.Term !{} =
        return Snd(p)
    define star() : Lambda.Term !{} =
        return Star
    define variable(i : Int) : Lambda.Term !{} =
        return Lambda.Term.var(i)

define binders(t : Lambda.Term, given : Bool) : Bool !{} =
    Lambda.Term.fold[Bool](leaf, abstraction, both, both, one, one, none, variable, t)
where
    define leaf(name : String) : Bool !{} =
        return true
    define none() : Bool !{} =
        return true
    define variable(i : Int) : Bool !{} =
        return true
    define one(x : Bool) : Bool !{} =
        return x
    define both(x : Bool, y : Bool) : Bool !{} =
        return x && y
    define abstraction(a : Lambda.Annotation, inner : Bool) : Bool !{} =
        case a
            Given(_) =>
                return given && inner
            Omitted =>
                return (not given) && inner

#! Whether every binder of `t` is annotated.
export define annotated(t : Lambda.Term) : Bool !{} =
    binders(t, true)

#! Whether no binder of `t` is annotated.
export define plain(t : Lambda.Term) : Bool !{} =
    binders(t, false)
```

## Tests

The property checks, on 300 generated terms, that the erasure of a term is plain and that erasing it a second time returns the same term. Two further checks illustrate the generated step on single terms. In $(\pi_1 \langle I, \star \rangle)\, (I\, c)$, with $I = \lambda x.\, x$, the step contracts the projection in function position before the redex in the argument, and $\Omega$ steps to itself. The last test applies `annotated` and `plain` to an annotated identity, a bare identity and the application of the first to the second, which mixes the two kinds of binder and is thus not annotated.

```qvr
define erasure_is_plain(t : Lambda.Term) : Bool !{} =
    let e <- erase(t)
    let twice <- erase(e)
    let bare <- plain(e)
    let same <- Lambda.Term.eq(twice, e)
    return bare && same

property "erasure leaves a bare term and is idempotent" [cases=300, seed=1, size=6] forall (t : Lambda.Term) =
    expect erasure_is_plain(t)

define next(t : Lambda.Term) : D.Option[Lambda.Term] !{} =
    let r <- Lambda.Term.step(t)
    case r
        Lambda.Term.Step.some(u) =>
            return D.Some(u)
        Lambda.Term.Step.none =>
            return D.None

define leftmost_first() : Bool !{} =
    let i = Lam(Omitted, Lambda.Term.var(0))
    let t = App(Fst(Pair(i, Star)), App(i, Const("c")))
    let r <- next(t)
    case r
        D.Some(u) =>
            Lambda.Term.eq(u, App(i, App(i, Const("c"))))
        D.None =>
            return false

define omega_loops() : Bool !{} =
    let w = Lam(Omitted, App(Lambda.Term.var(0), Lambda.Term.var(0)))
    let o = App(w, w)
    let r <- next(o)
    case r
        D.Some(u) =>
            Lambda.Term.eq(u, o)
        D.None =>
            return false

define annotations() : Bool * Bool * Bool !{} =
    let typed = Lam(Given(Base("e")), Lambda.Term.var(0))
    let bare = Lam(Omitted, Lambda.Term.var(0))
    let mixed = App(typed, bare)
    let a <- annotated(typed)
    let b <- plain(bare)
    let c <- annotated(mixed)
    return (a, b, c)

test "the generated step contracts the leftmost outermost redex" =
    expect leftmost_first()
    expect omega_loops()

test "a term is annotated, plain or neither" =
    expect annotations() == (true, true, false)
```
