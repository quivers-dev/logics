---
title: "Terms and types of the simply typed lambda calculus"
description: "Types with base types and rigid type variables, terms with annotated or bare binders, the beta and projection rules as oriented equations, and erasure of annotations."
---

This module declares the syntax that the rest of [`lambda_calculus`](../lambda_calculus.qvr.md) works with. A term may
carry the type of each bound variable on its binder, as in Church's formulation, or leave it out, as in Curry's. Both
are terms of one syntax: a binder carries an annotation that is given or omitted.

## Types and terms

The types are

$$
A, B ::= b \mid \alpha \mid A \to B \mid A \times B \mid \mathbf{1},
$$

with base types $b$ and type variables $\alpha$, both named. A type variable is *rigid*: it stands for an unknown fixed
type, and a term has type $\alpha \to \alpha$ only if it has that type whatever $\alpha$ is. The terms are

$$
M, N ::= x \mid c \mid \lambda x{:}A.\, M \mid \lambda x.\, M \mid M\, N \mid \langle M, N \rangle \mid \pi_1 M \mid \pi_2 M \mid \star,
$$

with variables as de Bruijn indices, named constants $c$, and binders whose annotation is `Given(A)` or `Omitted`.
The syntax declaration generates capture-avoiding substitution and equality of terms and types.

The declaration also states the three contractions of a redex as oriented equations,

$$
(\lambda x.\, M)\, N \to M[N/x], \qquad \pi_1 \langle M, N \rangle \to M, \qquad \pi_2 \langle M, N \rangle \to N,
$$

and from them the compiler generates `Lambda.Term.step`, which contracts the leftmost outermost redex, and
`Lambda.Term.normalize`, which repeats it. The equations are oriented by hand, and the compiler cannot prove that they
terminate, since beta substitutes a term into a scope. They do not terminate on every term:
$\Omega = (\lambda x.\, x\, x)\, (\lambda x.\, x\, x)$ steps to itself. The declaration therefore records termination
as an assumption, and [`lambda_calculus.reduction`](reduction.qvr.md) calls `normalize` only on terms that have a type,
which are strongly normalizing, and bounds the number of steps on any other term. The three rules have no critical
pairs, so they are confluent on every term.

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
```

## Constants

A term may use named constants, whose types a signature in the sense of the typed lambda calculus gives. A type
variable in a constant's type is rigid.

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

`erase` removes every annotation. `annotated` says whether every binder is annotated and `plain` whether none is. All
three recurse on the term they are given.

```qvr
#! Remove every binder annotation.
export define erase(t : Lambda.Term) : Lambda.Term !{} =
    case t
        Lambda.Term.var(_) =>
            return t
        Const(_) =>
            return t
        Star =>
            return t
        App(f, a) =>
            let g <- erase(f)
            let b <- erase(a)
            return App(g, b)
        Pair(a, b) =>
            let x <- erase(a)
            let y <- erase(b)
            return Pair(x, y)
        Fst(p) =>
            let q <- erase(p)
            return Fst(q)
        Snd(p) =>
            let q <- erase(p)
            return Snd(q)
        Lam(_, body) =>
            let inner <- erase(body)
            return Lam(Omitted, inner)

define binders(t : Lambda.Term, given : Bool) : Bool !{} =
    case t
        Lambda.Term.var(_) =>
            return true
        Const(_) =>
            return true
        Star =>
            return true
        App(f, a) =>
            let left <- binders(f, given)
            let right <- binders(a, given)
            return left && right
        Pair(a, b) =>
            let left <- binders(a, given)
            let right <- binders(b, given)
            return left && right
        Fst(p) =>
            binders(p, given)
        Snd(p) =>
            binders(p, given)
        Lam(Given(_), body) =>
            let inner <- binders(body, given)
            return given && inner
        Lam(Omitted, body) =>
            let inner <- binders(body, given)
            return (not given) && inner

#! Whether every binder of `t` is annotated.
export define annotated(t : Lambda.Term) : Bool !{} =
    binders(t, true)

#! Whether no binder of `t` is annotated.
export define plain(t : Lambda.Term) : Bool !{} =
    binders(t, false)
```

## Tests

Erasure leaves a bare term, and erasing twice is erasing once. Both are checked on generated terms. The generated step
contracts the leftmost outermost redex: in $(\pi_1 \langle I, \star \rangle)\, (I\, c)$ it contracts the projection in
function position before the redex in the argument, and $\Omega$ steps to itself.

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
