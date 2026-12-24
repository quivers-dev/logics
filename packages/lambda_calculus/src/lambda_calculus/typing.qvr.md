---
title: "Type inference, elaboration and typed normalization"
description: "Inference of the types of terms with omitted annotations over a signature of constants, principal types, elaboration into Church terms, and normalization of typable terms."
---

A term whose binders carry no types still has a type, if any, and stands for a Church term with the annotations restored. This module infers the type of a term with omitted annotations using the unifier of [`lambda_calculus.unification`](unification.qvr.md), names what nothing determines with [`lambda_calculus.generalization`](generalization.qvr.md), and normalizes typable terms with [`lambda_calculus.reduction`](reduction.qvr.md). The type formers are the arrow, the product and the unit type of [`lambda_calculus.syntax`](syntax.qvr.md).

## Inference

Inference follows the term. The $n$-th omitted binder in preorder (a binder before its body, a function before its argument) receives the variable `Binder(n)`. The `Fresh` variables are numbered by a counter that inference threads through the term: an application first infers its function and its argument and then takes one variable for its result, and a projection first infers its argument and then takes two, one for each component of the product. No two of these variables are thus equal, and elaboration can read the type of each omitted binder from the solution by its position alone.

Inference is a typing judgment read as an algorithm. Its rules are those that [`lambda_calculus.checking`](checking.qvr.md) states for Church terms, with an inference variable where an annotation is missing. A QVR `judgment` over the syntax would solve the same equations by unification, but a compiled judgment runs on the host, through `Program.judgments`, and cannot be called from a QVR computation. Since the logics of [`lambda_calculus`](../lambda_calculus.qvr.md) call inference from QVR, `infer` is a recursion on the term that threads the substitution and the two counters.

`Inference` is the result of that recursion: either a type with the substitution and the two counters, or the `Problem` that leaves the term untypable.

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

# A term as the step that adds the type variables of its constants' types.
family Gather : Type = D.List[String] -> D.List[String] !{}

#! The state of inference: a type, a substitution, the number of omitted
#! binders met so far, and the next unused `Fresh` variable.
export family Inference : Type
    constructor Typed : Inferred * Solution * Int * Int -> Inference
    constructor Untypable : Problem -> Inference

# A term as its inference from a context, a substitution, the number of
# omitted binders met so far and the next unused `Fresh` variable.
family Infer : Type = D.List[Inferred] * Solution * Int * Int -> Inference !{}
```

## Typing with constants

`Typing(Sig)` gathers inference, checking against a goal, elaboration and normalization for terms over the constants of a `Constants` module `Sig`, and `Pure` is `Typing(NoConstants)`. Contexts list types innermost first. `infer` returns `Untypable` with `FreeVariable(i)` for an index outside the context, with `UnknownConstant(c)` for a constant that `Sig` does not list, and with the `Clash` or `Cyclic` that unification reports otherwise.

A term *has type* $A$ in a context when its inferred type unifies with $A$, with the type variables of $A$ and of the context rigid. `has_type` decides this for terms whose annotations are given, omitted or mixed. `principal` returns the inferred type itself, with each undetermined variable named apart from the type variables of the context, of the term's annotations and of the resolved type, the last of which include those of any constant whose type occurs in it.

`elaborate` returns a Church term of the goal type whose erasure is the erasure of the input, or the `Problem` when the input does not have the goal type. It names undetermined binder types apart from the type variables of the context, the goal, the term's annotations and the types of the constants that the term uses. `normalize` takes no goal. It returns the normal form of a term that has some type in the context, and the `Problem` for a term that has none.

That the inferred type is principal, in that every type of the term is an instance of it, is the standard property of this algorithm. The tests below compare `principal` with the known principal type of the S combinator and check that generated terms have the type it returns. They do not check that every other type of a term is an instance.

```qvr
export module Typing(Sig : Constants)
    #! The type of `t` in a context of inferred types, innermost first: the
    #! derived fold of `t` into its inference from a context, a substitution
    #! and the two counters.
    export define infer(gamma : D.List[Inferred], t : Lambda.Term, solution : Solution, omitted : Int, counter : Int) : Inference !{} =
        let run <- Lambda.Term.fold[Infer](constant, abstraction, application, pair, first, second, star, variable, t)
        run(gamma, solution, omitted, counter)
    where
        define variable(i : Int) : Infer !{} =
            return at
        where
            define at(ctx : D.List[Inferred], s : Solution, binders : Int, next : Int) : Inference !{} =
                let found <- D.nth[Inferred](ctx, i)
                case found
                    D.Some(a) =>
                        return Typed(a, s, binders, next)
                    D.None =>
                        return Untypable(FreeVariable(i))
        define constant(name : String) : Infer !{} =
            return at
        where
            define at(ctx : D.List[Inferred], s : Solution, binders : Int, next : Int) : Inference !{} =
                let found <- Sig.constant_type(name)
                case found
                    D.Some(a) =>
                        let x <- lift(a)
                        return Typed(x, s, binders, next)
                    D.None =>
                        return Untypable(UnknownConstant(name))
        define star() : Infer !{} =
            return at
        where
            define at(ctx : D.List[Inferred], s : Solution, binders : Int, next : Int) : Inference !{} =
                return Typed(UnitOf, s, binders, next)
        define abstraction(annotation : Lambda.Annotation, body : Infer) : Infer !{} =
            return at
        where
            define at(ctx : D.List[Inferred], s : Solution, binders : Int, next : Int) : Inference !{} =
                case annotation
                    Given(a) =>
                        let x <- lift(a)
                        let inner <- body(D.Cons(x, ctx), s, binders, next)
                        arrow(x, inner)
                    Omitted =>
                        let x = Meta(Binder(binders))
                        let inner <- body(D.Cons(x, ctx), s, binders + 1, next)
                        arrow(x, inner)
        define arrow(x : Inferred, inner : Inference) : Inference !{} =
            case inner
                Typed(b, u, k, n) =>
                    return Typed(ArrowOf(x, b), u, k, n)
                Untypable(p) =>
                    return Untypable(p)
        define application(f : Infer, a : Infer) : Infer !{} =
            return at
        where
            define at(ctx : D.List[Inferred], s : Solution, binders : Int, next : Int) : Inference !{} =
                let left <- f(ctx, s, binders, next)
                case left
                    Typed(tf, u, k, n) =>
                        let right <- a(ctx, u, k, n)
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
        define pair(x : Infer, y : Infer) : Infer !{} =
            return at
        where
            define at(ctx : D.List[Inferred], s : Solution, binders : Int, next : Int) : Inference !{} =
                let left <- x(ctx, s, binders, next)
                case left
                    Typed(ta, u, k, n) =>
                        let right <- y(ctx, u, k, n)
                        case right
                            Typed(tb, v, j, m) =>
                                return Typed(ProductOf(ta, tb), v, j, m)
                            Untypable(p) =>
                                return Untypable(p)
                    Untypable(p) =>
                        return Untypable(p)
        define first(p : Infer) : Infer !{} =
            projection(p, true)
        define second(p : Infer) : Infer !{} =
            projection(p, false)
        define projection(p : Infer, left : Bool) : Infer !{} =
            return at
        where
            define at(ctx : D.List[Inferred], s : Solution, binders : Int, next : Int) : Inference !{} =
                let inner <- p(ctx, s, binders, next)
                case inner
                    Typed(tp, u, k, n) =>
                        let l = Meta(Fresh(n))
                        let r = Meta(Fresh(n + 1))
                        let solved <- unify(tp, ProductOf(l, r), u)
                        case solved
                            D.Ok(w) =>
                                if left then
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
        let collect <- Lambda.Term.fold[Gather](constant, abstraction, both, both, same, same, nothing, variable, t)
        collect(acc)
    where
        define keep(names : D.List[String]) : D.List[String] !{} =
            return names
        define constant(name : String) : Gather !{} =
            return add
        where
            define add(names : D.List[String]) : D.List[String] !{} =
                let found <- Sig.constant_type(name)
                case found
                    D.Some(a) =>
                        type_names(a, names)
                    D.None =>
                        return names
        define abstraction(a : Lambda.Annotation, body : Gather) : Gather !{} =
            return body
        define both(x : Gather, y : Gather) : Gather !{} =
            return add
        where
            define add(names : D.List[String]) : D.List[String] !{} =
                let left <- x(names)
                y(left)
        define same(x : Gather) : Gather !{} =
            return x
        define nothing() : Gather !{} =
            return keep
        define variable(i : Int) : Gather !{} =
            return keep

    #! The inferred type of `t`, with each undetermined variable named apart
    #! from the type variables of the context, of the term's annotations, of
    #! the types of the constants the term uses, and of the resolved type
    #! itself.
    export define principal(ctx : D.List[Lambda.Type], t : Lambda.Term) : D.Result[Problem, Lambda.Type] !{} =
        let xs <- lift_all(ctx)
        let result <- infer(xs, t, Solved(D.Nil), 0, 0)
        case result
            Typed(a, s, _, _) =>
                let solved <- resolve(s, a)
                let from_context <- context_names(ctx, D.Nil)
                let from_term <- term_names(t, from_context)
                let from_constants <- constant_names(t, from_term)
                let used <- rigid_names(solved, from_constants)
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

The unit tests check single terms, and I group them by the export they concern.

For normalization, $\Omega$ is `Unfinished` under a bound of 50 steps and `normalize` refuses it with `Cyclic`. The term $(\lambda x.\, c)\, \Omega$ reaches $c$ under `reduce`, and `normalize` refuses it too, though it has a normal form. Under `Pure`, the problem reported for that term is the unlisted constant $c$, which inference meets before $\Omega$. For $\pi_1 \langle K\, y\, x, \star \rangle$ in a context that types $x$ and $y$, both normalizers return $y$.

For rigidity, the bare identity has the type $(u_0 \to u_0) \to (u_0 \to u_0)$ and does not have the type $u_0 \to u_1$. A type variable of the goal thus neither collides with an inference variable nor unifies with a different type variable.

For naming, elaborating $(\lambda f.\, x)\, (\lambda y.\, y)$ at $e$, with $x : e$ in the context, gives the undetermined type of $y$ the name `t0`, and the name `t2` when `t0` and `t1` occur in the context and the goal. With a constant $c : t_0$, the principal type of $\lambda x.\, \langle x, c \rangle$ is $t_1 \to t_1 \times t_0$, and elaborating $\pi_1 \langle (\lambda f.\, d)\, (\lambda y.\, y), c \rangle$ at $e$, with $d : e$, gives the type of $y$ the name `t1`. The principal type of the S combinator is $(t_0 \to t_1 \to t_2) \to (t_0 \to t_1) \to t_0 \to t_2$.

The two properties run on 300 generated terms each, in the empty context and without constants. A generated term that has no type there, which includes every term with a free variable or a constant, passes without further check, so the properties bear on the typable terms among those generated. The first checks that such a term elaborates at its principal type into a term that the Church checker accepts at that type and whose erasure is the erasure of the input. The second checks that `normalize` returns a term that has no further step and has the principal type of the input.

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

# (λx. d) Ω, with d : e listed, has a normal form that leftmost outermost
# reduction reaches; typed normalization still refuses it, since Ω has no
# type and inference meets the cycle of its self-application.
define discarded_omega() : Bool !{} =
    let o <- omega()
    let t = App(Lam(Omitted, Const("d")), o)
    let bounded <- reduce(5, t)
    let typed <- GenericTyping.normalize(D.Nil, t)
    case (bounded, typed)
        (Reached(Const("d")), D.Err(Cyclic(_, _))) =>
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

# π1 ⟨λx. x, c⟩ with c : t0 has the principal type t1 → t1: the variable of
# the identity is named apart from the constant's t0, which the type omits.
define principal_avoids_constant() : Bool !{} =
    let t = Fst(Pair(Lam(Omitted, Lambda.Term.var(0)), Const("c")))
    let found <- GenericTyping.principal(D.Nil, t)
    case found
        D.Ok(ty) =>
            Lambda.Type.eq(ty, Arrow(Var("t1"), Var("t1")))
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

# The bare terms with `size` constructors and no constant whose indices are
# below `depth`, from variables, abstractions, applications, pairs,
# projections and the unit element.
define terms_of(size : Int, depth : Int) : D.List[Lambda.Term] !{} =
    if size <= 1 then
        let indices <- D.range(0, depth)
        let vs <- D.List.map[Int, Lambda.Term](i -> Lambda.Term.var(i), indices)
        D.append[Lambda.Term](vs, D.Cons(Star, D.Nil))
    else
        let bodies <- terms_of(size - 1, depth + 1)
        let inner <- terms_of(size - 1, depth)
        let lams <- D.List.map[Lambda.Term, Lambda.Term](b -> Lam(Omitted, b), bodies)
        let firsts <- D.List.map[Lambda.Term, Lambda.Term](q -> Fst(q), inner)
        let seconds <- D.List.map[Lambda.Term, Lambda.Term](q -> Snd(q), inner)
        let splits <- D.range(1, size - 1)
        let groups <- D.List.map[Int, D.List[Lambda.Term]](binary, splits)
        let combined <- D.concat[Lambda.Term](groups)
        let unary <- D.append[Lambda.Term](firsts, seconds)
        let some <- D.append[Lambda.Term](lams, unary)
        D.append[Lambda.Term](some, combined)
where
    define binary(left : Int) : D.List[Lambda.Term] !{} =
        let xs <- terms_of(left, depth)
        let ys <- terms_of(size - 1 - left, depth)
        let rows <- D.List.map[Lambda.Term, D.List[Lambda.Term]](x -> joined(x, ys), xs)
        D.concat[Lambda.Term](rows)

# The applications and the pairs of `x` with each term of `ys`.
define joined(x : Lambda.Term, ys : D.List[Lambda.Term]) : D.List[Lambda.Term] !{} =
    let apps <- D.List.map[Lambda.Term, Lambda.Term](y -> App(x, y), ys)
    let pairs <- D.List.map[Lambda.Term, Lambda.Term](y -> Pair(x, y), ys)
    D.append[Lambda.Term](apps, pairs)

define typable(t : Lambda.Term) : Bool !{} =
    let found <- Pure.principal(D.Nil, t)
    D.is_ok[Problem, Lambda.Type](found)

# The number of closed terms of the size, the number of them with a type, and
# whether the two properties above hold of every one of them.
define exhaustive(size : Int) : Int * Int * Bool !{} =
    let ts <- terms_of(size, 0)
    let n <- D.length[Lambda.Term](ts)
    let typed <- D.filter[Lambda.Term](typable, ts)
    let k <- D.length[Lambda.Term](typed)
    let elaborated <- D.all[Lambda.Term](elaborates_at_principal, typed)
    let reduced <- D.all[Lambda.Term](subject_reduction, typed)
    return (n, k, elaborated && reduced)

property "a term elaborates at its principal type into a Church term with the same erasure" [cases=300, seed=1, size=6] forall (t : Lambda.Term) =
    expect elaborates_at_principal(t)

property "the normal form of a typable term is normal and has its type" [cases=300, seed=2, size=6] forall (t : Lambda.Term) =
    expect subject_reduction(t)

test "every closed term of up to five constructors with a type elaborates and normalizes at it" [fuel=100000000] =
    expect exhaustive(1) == (1, 1, true)
    expect exhaustive(2) == (4, 2, true)
    expect exhaustive(3) == (17, 6, true)
    expect exhaustive(4) == (82, 25, true)
    expect exhaustive(5) == (435, 111, true)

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
    expect principal_avoids_constant()
    expect elaborate_with_constant()
```
