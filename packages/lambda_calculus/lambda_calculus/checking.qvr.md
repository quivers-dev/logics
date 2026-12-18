---
title: "Checking Church terms"
description: "The type of a term whose binders are all annotated, computed by structural recursion, or the reason it has none."
---

A Church term has every binder annotated, and its type in a context is computed by recursion on the term, with no
unification. The rules are

$$
\frac{\Gamma(x) = A}{\Gamma \vdash x : A} \qquad
\frac{\Gamma, x{:}A \vdash M : B}{\Gamma \vdash \lambda x{:}A.\, M : A \to B} \qquad
\frac{\Gamma \vdash M : A \to B \quad \Gamma \vdash N : A}{\Gamma \vdash M\, N : B} \qquad
\frac{\Gamma \vdash M : A \times B}{\Gamma \vdash \pi_1 M : A}
$$

and likewise for constants, pairs, the second projection and $\star : \mathbf{1}$, over the syntax of
[`lambda_calculus.syntax`](syntax.qvr.md). A context lists the types of the bound variables, innermost first.
`type_of` returns the type or the reason there is none, and `checks` compares the type with a goal.

The rules are those of a typing judgment, and QVR can state them as a `judgment` over the syntax. A judgment runs on
the host, through `Program.judgments`, and no QVR computation can call it, so the checker that the logics of
[`lambda_calculus`](../lambda_calculus.qvr.md) call from QVR is the structural recursion below. Each of its cases is
the rule for one constructor, and a rejection names the rule that failed.

```qvr
import std.data as D
import lambda_calculus.syntax as S
open S

#! Why a Church term has no type.
export family Rejection : Type
    constructor Unbound : Int -> Rejection
    constructor Unlisted : String -> Rejection
    constructor Unannotated : Rejection
    constructor ArgumentMismatch : Lambda.Type * Lambda.Type -> Rejection
    constructor NotFunction : Lambda.Type -> Rejection
    constructor NotProduct : Lambda.Type -> Rejection

export module Checking(Sig : Constants)
    #! The type of a Church term in a context, innermost binder first.
    export define type_of(ctx : D.List[Lambda.Type], t : Lambda.Term) : D.Result[Rejection, Lambda.Type] !{} =
        case t
            Lambda.Term.var(i) =>
                let found <- D.nth[Lambda.Type](ctx, i)
                case found
                    D.Some(a) =>
                        return D.Ok(a)
                    D.None =>
                        return D.Err(Unbound(i))
            Const(name) =>
                let found <- Sig.constant_type(name)
                case found
                    D.Some(a) =>
                        return D.Ok(a)
                    D.None =>
                        return D.Err(Unlisted(name))
            Star =>
                return D.Ok(Unit)
            Lam(Given(a), body) =>
                let inner <- type_of(D.Cons(a, ctx), body)
                case inner
                    D.Ok(b) =>
                        return D.Ok(Arrow(a, b))
                    D.Err(e) =>
                        return D.Err(e)
            Lam(Omitted, _) =>
                return D.Err(Unannotated)
            App(f, x) =>
                let left <- type_of(ctx, f)
                let right <- type_of(ctx, x)
                case (left, right)
                    (D.Ok(tf), D.Ok(tx)) =>
                        case tf
                            Arrow(a, b) =>
                                let fits <- Lambda.Type.eq(a, tx)
                                if fits then
                                    return D.Ok(b)
                                else
                                    return D.Err(ArgumentMismatch(a, tx))
                            _ =>
                                return D.Err(NotFunction(tf))
                    (D.Err(e), _) =>
                        return D.Err(e)
                    (_, D.Err(e)) =>
                        return D.Err(e)
            Pair(a, b) =>
                let left <- type_of(ctx, a)
                let right <- type_of(ctx, b)
                case (left, right)
                    (D.Ok(x), D.Ok(y)) =>
                        return D.Ok(Product(x, y))
                    (D.Err(e), _) =>
                        return D.Err(e)
                    (_, D.Err(e)) =>
                        return D.Err(e)
            Fst(p) =>
                let inner <- type_of(ctx, p)
                case inner
                    D.Ok(Product(a, _)) =>
                        return D.Ok(a)
                    D.Ok(other) =>
                        return D.Err(NotProduct(other))
                    D.Err(e) =>
                        return D.Err(e)
            Snd(p) =>
                let inner <- type_of(ctx, p)
                case inner
                    D.Ok(Product(_, b)) =>
                        return D.Ok(b)
                    D.Ok(other) =>
                        return D.Err(NotProduct(other))
                    D.Err(e) =>
                        return D.Err(e)

    #! Whether a Church term has the goal type in the context.
    export define checks(ctx : D.List[Lambda.Type], t : Lambda.Term, goal : Lambda.Type) : Bool !{} =
        let found <- type_of(ctx, t)
        case found
            D.Ok(a) =>
                Lambda.Type.eq(a, goal)
            D.Err(_) =>
                return false

#! Checking without constants.
export module PureChecking = Checking(NoConstants)
```

## Tests

A self-application has no type, a projection needs a pair, an argument must have the domain type, a variable must be
bound, and a constant must be listed. Each rejection says which.

```qvr
define church_rejections() : Bool !{} =
    let x = Base("a")
    let y = Base("b")
    let ill = Lam(Given(x), App(Lambda.Term.var(0), Lambda.Term.var(0)))
    let first <- PureChecking.type_of(D.Nil, ill)
    let bad_pair = Fst(Lam(Given(x), Lambda.Term.var(0)))
    let second <- PureChecking.type_of(D.Nil, bad_pair)
    let wrong_arg = App(Lam(Given(x), Lambda.Term.var(0)), Lam(Given(y), Lambda.Term.var(0)))
    let third <- PureChecking.type_of(D.Nil, wrong_arg)
    let open_term <- PureChecking.type_of(D.Nil, Lambda.Term.var(0))
    let constant <- PureChecking.type_of(D.Nil, Const("c"))
    case (first, second, third, open_term, constant)
        (D.Err(NotFunction(Base("a"))), D.Err(NotProduct(_)), D.Err(ArgumentMismatch(_, _)), D.Err(Unbound(0)), D.Err(Unlisted("c"))) =>
            return true
        _ =>
            return false

define identity_checks() : Bool !{} =
    let e = Base("e")
    let id = Lam(Given(e), Lambda.Term.var(0))
    let ok <- PureChecking.checks(D.Nil, id, Arrow(e, e))
    let wrong <- PureChecking.checks(D.Nil, id, e)
    return ok && not wrong

test "the Church checker says why a term has no type" =
    expect church_rejections()

test "the annotated identity has the arrow type and no other" =
    expect identity_checks()
```
