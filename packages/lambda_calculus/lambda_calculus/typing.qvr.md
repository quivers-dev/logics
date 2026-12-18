---
title: "Type inference, elaboration and typed normalization"
description: "Inference of the types of terms with omitted annotations over a signature of constants, principal types, elaboration into Church terms, and normalization of typable terms."
---

A term with omitted annotations is typed by inference. This module infers its type with the unifier of
[`lambda_calculus.unification`](unification.qvr.md), names what nothing determines with
[`lambda_calculus.generalization`](generalization.qvr.md), and normalizes typable terms with
[`lambda_calculus.reduction`](reduction.qvr.md).

## Inference

Inference follows the term. The $n$-th omitted binder in preorder (a binder before its body, a function before its
argument) gets the variable `Binder(n)`. The `Fresh` variables are numbered by a counter that inference threads through
the term: an application first infers its function and its argument, then takes one variable for its result, and a
projection first infers the pair, then takes two, one for each component. Thus no two of these variables are equal, and elaboration reads the type of each omitted binder from the solution by its
position alone.

Inference is a typing judgment read as an algorithm, and its rules are those that
[`lambda_calculus.checking`](checking.qvr.md) states for Church terms, with an inference variable where an annotation
is missing. A QVR `judgment` over the syntax would solve the same equations by unification on the host, through
`Program.judgments`, but no QVR computation can call it, and the logics of [`lambda_calculus`](../lambda_calculus.qvr.md)
need inference from QVR. `infer` is thus a recursion on the term, which threads the substitution and the two counters.

```qvr
import std.data as D
import lambda_calculus.syntax as S
import lambda_calculus.unification as U
import lambda_calculus.generalization as G
import lambda_calculus.reduction as R
import lambda_calculus.checking as C
open S
open U
open G
open R

#! The state of inference: a type, a substitution, the number of omitted
#! binders met so far, and the next unused `Fresh` variable.
export family Inference : Type
    constructor Typed : Inferred * Solution * Int * Int -> Inference
    constructor Untypable : Problem -> Inference
```

## Typing with constants

`Typing(Sig)` gathers inference, checking against a goal, elaboration and normalization for terms over the constants
of `Sig`. A term *has type* $A$ when some solution of its equations makes its inferred type equal to $A$, with the
type variables of $A$ rigid. `principal` gives the inferred type itself, with its undetermined variables named.

```qvr
export module Typing(Sig : Constants)
    #! The type of `t` in a context of inferred types, innermost first.
    export define infer(ctx : D.List[Inferred], t : Lambda.Term, s : Solution, binders : Int, next : Int) : Inference !{} =
        case t
            Lambda.Term.var(i) =>
                let found <- D.nth[Inferred](ctx, i)
                case found
                    D.Some(a) =>
                        return Typed(a, s, binders, next)
                    D.None =>
                        return Untypable(FreeVariable(i))
            Const(name) =>
                let found <- Sig.constant_type(name)
                case found
                    D.Some(a) =>
                        let x <- lift(a)
                        return Typed(x, s, binders, next)
                    D.None =>
                        return Untypable(UnknownConstant(name))
            Star =>
                return Typed(UnitOf, s, binders, next)
            Lam(Given(a), body) =>
                let x <- lift(a)
                let inner <- infer(D.Cons(x, ctx), body, s, binders, next)
                case inner
                    Typed(b, u, k, n) =>
                        return Typed(ArrowOf(x, b), u, k, n)
                    Untypable(p) =>
                        return Untypable(p)
            Lam(Omitted, body) =>
                let x = Meta(Binder(binders))
                let inner <- infer(D.Cons(x, ctx), body, s, binders + 1, next)
                case inner
                    Typed(b, u, k, n) =>
                        return Typed(ArrowOf(x, b), u, k, n)
                    Untypable(p) =>
                        return Untypable(p)
            App(f, a) =>
                let left <- infer(ctx, f, s, binders, next)
                case left
                    Typed(tf, u, k, n) =>
                        let right <- infer(ctx, a, u, k, n)
                        case right
                            Typed(ta, v, j, m) =>
                                let r = Meta(Fresh(m))
                                let solved <- unify(tf, ArrowOf(ta, r), v)
                                case solved
                                    D.Ok(w) =>
                                        return Typed(r, w, j, m + 1)
                                    D.Err(p) =>
                                        return Untypable(p)
                            Untypable(p) =>
                                return Untypable(p)
                    Untypable(p) =>
                        return Untypable(p)
            Pair(a, b) =>
                let left <- infer(ctx, a, s, binders, next)
                case left
                    Typed(ta, u, k, n) =>
                        let right <- infer(ctx, b, u, k, n)
                        case right
                            Typed(tb, v, j, m) =>
                                return Typed(ProductOf(ta, tb), v, j, m)
                            Untypable(p) =>
                                return Untypable(p)
                    Untypable(p) =>
                        return Untypable(p)
            Fst(p) =>
                project(ctx, p, s, binders, next, true)
            Snd(p) =>
                project(ctx, p, s, binders, next, false)

    define project(ctx : D.List[Inferred], p : Lambda.Term, s : Solution, binders : Int, next : Int, first : Bool) : Inference !{} =
        let inner <- infer(ctx, p, s, binders, next)
        case inner
            Typed(tp, u, k, n) =>
                let l = Meta(Fresh(n))
                let r = Meta(Fresh(n + 1))
                let solved <- unify(tp, ProductOf(l, r), u)
                case solved
                    D.Ok(w) =>
                        if first then
                            return Typed(l, w, k, n + 2)
                        else
                            return Typed(r, w, k, n + 2)
                    D.Err(e) =>
                        return Untypable(e)
            Untypable(e) =>
                return Untypable(e)

    define lift_all(ctx : D.List[Lambda.Type]) : D.List[Inferred] !{} =
        D.List.map[Lambda.Type, Inferred](lift, ctx)

    # Inference in a context of types, then unification with the goal.
    define against(ctx : D.List[Lambda.Type], t : Lambda.Term, goal : Lambda.Type) : D.Result[Problem, Solution] !{} =
        let xs <- lift_all(ctx)
        let result <- infer(xs, t, Solved(D.Nil), 0, 0)
        case result
            Typed(a, s, _, _) =>
                let g <- lift(goal)
                unify(a, g, s)
            Untypable(p) =>
                return D.Err(p)

    # The type variables in the types of the constants that `t` uses.
    define constant_names(t : Lambda.Term, acc : D.List[String]) : D.List[String] !{} =
        case t
            Const(name) =>
                let found <- Sig.constant_type(name)
                case found
                    D.Some(a) =>
                        type_names(a, acc)
                    D.None =>
                        return acc
            Lam(_, body) =>
                constant_names(body, acc)
            App(f, x) =>
                let left <- constant_names(f, acc)
                constant_names(x, left)
            Pair(a, b) =>
                let left <- constant_names(a, acc)
                constant_names(b, left)
            Fst(p) =>
                constant_names(p, acc)
            Snd(p) =>
                constant_names(p, acc)
            _ =>
                return acc

    #! The inferred type of `t`, with each undetermined variable named apart
    #! from the type variables of the context, of the term's annotations, and
    #! of the resolved type itself, which include those of the constants that
    #! occur in it.
    export define principal(ctx : D.List[Lambda.Type], t : Lambda.Term) : D.Result[Problem, Lambda.Type] !{} =
        let xs <- lift_all(ctx)
        let result <- infer(xs, t, Solved(D.Nil), 0, 0)
        case result
            Typed(a, s, _, _) =>
                let solved <- resolve(s, a)
                let from_context <- context_names(ctx, D.Nil)
                let from_term <- term_names(t, from_context)
                let used <- rigid_names(solved, from_term)
                let (ty, _) <- lower(solved, Names(D.Nil, used, 0))
                return D.Ok(ty)
            Untypable(p) =>
                return D.Err(p)

    #! Whether `t` has the goal type in the context.
    export define has_type(ctx : D.List[Lambda.Type], t : Lambda.Term, goal : Lambda.Type) : Bool !{} =
        let found <- against(ctx, t, goal)
        D.is_ok[Problem, Solution](found)

    #! A Church term of the goal type whose erasure is the erasure of `t`.
    #! Undetermined binder types become type variables named apart from those
    #! of the context, the goal, the term's annotations and the types of the
    #! constants the term uses.
    export define elaborate(ctx : D.List[Lambda.Type], t : Lambda.Term, goal : Lambda.Type) : D.Result[Problem, Lambda.Term] !{} =
        let found <- against(ctx, t, goal)
        case found
            D.Ok(s) =>
                let from_context <- context_names(ctx, D.Nil)
                let from_goal <- type_names(goal, from_context)
                let from_term <- term_names(t, from_goal)
                let used <- constant_names(t, from_term)
                let (filled, _, _) <- annotate(t, s, 0, Names(D.Nil, used, 0))
                return D.Ok(filled)
            D.Err(p) =>
                return D.Err(p)

    #! The normal form of a typable term; a term with no type is refused.
    export define normalize(ctx : D.List[Lambda.Type], t : Lambda.Term) : D.Result[Problem, Lambda.Term] !{} =
        let xs <- lift_all(ctx)
        let result <- infer(xs, t, Solved(D.Nil), 0, 0)
        case result
            Typed(_, _, _, _) =>
                let n <- normal_form(t)
                return D.Ok(n)
            Untypable(p) =>
                return D.Err(p)

#! Typing without constants.
export module Pure = Typing(NoConstants)
```

## Tests

A type variable of the goal is rigid and distinct from every inference variable. Elaboration names an undetermined
binder type apart from the type variables in use, including those of the constants a term uses. $\Omega$ has no type,
so typed normalization refuses it, and refuses $(\lambda x.\, c)\, \Omega$ too, though that term has a normal form.
The properties check, on generated closed terms, that a term elaborates at its principal type into a Church term of
that type whose erasure is the erasure of the term, and that its normal form has the same type.

```qvr
# S = λx. λy. λz. x z (y z), bare.
define s_combinator() : Lambda.Term !{} =
    let x = Lambda.Term.var(2)
    let y = Lambda.Term.var(1)
    let z = Lambda.Term.var(0)
    return Lam(Omitted, Lam(Omitted, Lam(Omitted, App(App(x, z), App(y, z)))))

define s_type() : Lambda.Type !{} =
    let x <- a()
    let y <- b()
    let c = Base("c")
    return Arrow(Arrow(x, Arrow(y, c)), Arrow(Arrow(x, y), Arrow(x, c)))

# Constants whose types mention the type variable t0.
module Generic : Constants
    export define constant_type(name : String) : D.Option[Lambda.Type] !{} =
        if name == "c" then
            return D.Some(Var("t0"))
        else
            if name == "d" then
                return D.Some(Base("e"))
            else
                return D.None

module GenericTyping = Typing(Generic)

define a() : Lambda.Type !{} =
    return Base("a")

define b() : Lambda.Type !{} =
    return Base("b")

define self_application() : Lambda.Term !{} =
    return Lam(Omitted, App(Lambda.Term.var(0), Lambda.Term.var(0)))

define omega() : Lambda.Term !{} =
    let w <- self_application()
    return App(w, w)

# Ω has no normal form: bounded reduction stops at Ω, and typed
# normalization refuses it.
define omega_guarded() : Bool !{} =
    let o <- omega()
    let bounded <- reduce(50, o)
    let typed <- Pure.normalize(D.Nil, o)
    case (bounded, typed)
        (Unfinished(t), D.Err(Cyclic(_, _))) =>
            Lambda.Term.eq(t, o)
        _ =>
            return false

# (λx. c) Ω has a normal form that leftmost outermost reduction reaches;
# typed normalization still refuses it, since Ω has no type.
define discarded_omega() : Bool !{} =
    let o <- omega()
    let t = App(Lam(Omitted, Const("c")), o)
    let bounded <- reduce(5, t)
    let typed <- Pure.normalize(D.Nil, t)
    case (bounded, typed)
        (Reached(Const("c")), D.Err(_)) =>
            return true
        _ =>
            return false

# K x y = x, and the projections of a pair.
define normal_forms() : Bool !{} =
    let k = Lam(Omitted, Lam(Omitted, Lambda.Term.var(1)))
    let x <- a()
    let y <- b()
    let ctx = D.Cons(x, D.Cons(y, D.Nil))
    let t = Fst(Pair(App(App(k, Lambda.Term.var(1)), Lambda.Term.var(0)), Star))
    let bounded <- reduce(10, t)
    let typed <- Pure.normalize(ctx, t)
    let short <- reduce(1, t)
    case (bounded, typed, short)
        (Reached(u), D.Ok(v), Unfinished(_)) =>
            let one <- Lambda.Term.eq(u, Lambda.Term.var(1))
            let two <- Lambda.Term.eq(v, Lambda.Term.var(1))
            return one && two
        _ =>
            return false

# The bare identity at (u0 → u0) → (u0 → u0), for a type variable u0.
define collision() : Bool !{} =
    let t = Lam(Omitted, Lambda.Term.var(0))
    let x = Var("u0")
    let y = Arrow(x, x)
    Pure.has_type(D.Nil, t, Arrow(y, y))

# A type variable is rigid: the identity does not have type u0 → u1.
define rigid() : Bool !{} =
    let t = Lam(Omitted, Lambda.Term.var(0))
    let ok <- Pure.has_type(D.Nil, t, Arrow(Var("u0"), Var("u1")))
    return not ok

define leftover_term() : Lambda.Term !{} =
    return App(Lam(Omitted, Lambda.Term.var(1)), Lam(Omitted, Lambda.Term.var(0)))

# The binder of λy. y is undetermined; it becomes a new type variable.
define leftover() : Bool !{} =
    let e = Base("e")
    let ctx = D.Cons(e, D.Nil)
    let found <- Pure.elaborate(ctx, leftover_term(), e)
    case found
        D.Ok(t) =>
            let v = Var("t0")
            let expected = App(Lam(Given(Arrow(v, v)), Lambda.Term.var(1)), Lam(Given(v), Lambda.Term.var(0)))
            let same <- Lambda.Term.eq(t, expected)
            let ok <- C.PureChecking.checks(ctx, t, e)
            return same && ok
        D.Err(_) =>
            return false

# The new name avoids the type variables of the context and the goal.
define leftover_avoids() : Bool !{} =
    let ctx = D.Cons(Var("t1"), D.Cons(Var("t0"), D.Nil))
    let goal = Var("t1")
    let term = App(Lam(Omitted, Lambda.Term.var(1)), Lam(Omitted, Lambda.Term.var(0)))
    let found <- Pure.elaborate(ctx, term, goal)
    case found
        D.Ok(t) =>
            let v = Var("t2")
            let expected = App(Lam(Given(Arrow(v, v)), Lambda.Term.var(1)), Lam(Given(v), Lambda.Term.var(0)))
            let same <- Lambda.Term.eq(t, expected)
            let ok <- C.PureChecking.checks(ctx, t, goal)
            return same && ok
        D.Err(_) =>
            return false

# λx. ⟨x, c⟩ with c : t0 has the principal type t1 → t1 × t0: the type of x
# is named apart from the constant's t0.
define principal_with_constant() : Bool !{} =
    let t = Lam(Omitted, Pair(Lambda.Term.var(0), Const("c")))
    let found <- GenericTyping.principal(D.Nil, t)
    case found
        D.Ok(ty) =>
            Lambda.Type.eq(ty, Arrow(Var("t1"), Product(Var("t1"), Var("t0"))))
        D.Err(_) =>
            return false

# π1 ⟨(λf. d) (λy. y), c⟩ at e, with d : e and c : t0: the undetermined type
# of y is named t1, apart from the constant's t0, which is not in the goal.
define elaborate_with_constant() : Bool !{} =
    let inner = App(Lam(Omitted, Const("d")), Lam(Omitted, Lambda.Term.var(0)))
    let t = Fst(Pair(inner, Const("c")))
    let found <- GenericTyping.elaborate(D.Nil, t, Base("e"))
    let y = Var("t1")
    let expected = Fst(Pair(App(Lam(Given(Arrow(y, y)), Const("d")), Lam(Given(y), Lambda.Term.var(0))), Const("c")))
    case found
        D.Ok(u) =>
            Lambda.Term.eq(u, expected)
        D.Err(_) =>
            return false

define principal_type() : Bool !{} =
    let s <- s_combinator()
    let found <- Pure.principal(D.Nil, s)
    case found
        D.Ok(t) =>
            let x = Var("t0")
            let y = Var("t1")
            let z = Var("t2")
            let expected = Arrow(Arrow(x, Arrow(y, z)), Arrow(Arrow(x, y), Arrow(x, z)))
            Lambda.Type.eq(t, expected)
        D.Err(_) =>
            return false

define elaborates_at_principal(t : Lambda.Term) : Bool !{} =
    let found <- Pure.principal(D.Nil, t)
    case found
        D.Ok(ty) =>
            let filled <- Pure.elaborate(D.Nil, t, ty)
            case filled
                D.Ok(u) =>
                    let ok <- C.PureChecking.checks(D.Nil, u, ty)
                    let back <- erase(u)
                    let bare <- erase(t)
                    let same <- Lambda.Term.eq(back, bare)
                    return ok && same
                D.Err(_) =>
                    return false
        D.Err(_) =>
            return true

define subject_reduction(t : Lambda.Term) : Bool !{} =
    let found <- Pure.principal(D.Nil, t)
    case found
        D.Ok(ty) =>
            let n <- Pure.normalize(D.Nil, t)
            case n
                D.Ok(u) =>
                    let normal <- step(u)
                    let typed <- Pure.has_type(D.Nil, u, ty)
                    let can_step <- D.is_some[Lambda.Term](normal)
                    return typed && not can_step
                D.Err(_) =>
                    return false
        D.Err(_) =>
            return true

property "a term elaborates at its principal type into a Church term with the same erasure" [cases=300, seed=1, size=6] forall (t : Lambda.Term) =
    expect elaborates_at_principal(t)

property "the normal form of a typable term is normal and has its type" [cases=300, seed=2, size=6] forall (t : Lambda.Term) =
    expect subject_reduction(t)

test "a term with no normal form is unfinished under a bound and refused untyped" =
    expect omega_guarded()
    expect discarded_omega()

test "both normalizers reach the normal form of a typed term" =
    expect normal_forms()

test "a type variable of the goal does not collide with an inference variable" =
    expect collision()
    expect rigid()

test "elaboration names an undetermined binder type apart from those in use" =
    expect leftover()
    expect leftover_avoids()

test "the principal type of S names its variables" =
    expect principal_type()

test "undetermined variables are named apart from the types of constants" =
    expect principal_with_constant()
    expect elaborate_with_constant()
```
