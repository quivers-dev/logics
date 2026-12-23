---
title: "Checking Church terms"
description: "The type of a term whose binders are all annotated, computed by structural recursion, or the reason it has none."
---

A checker for fully annotated terms should return the type of a term or, when the term has none, the rule that fails. A Church term has every binder annotated, so its type in a context is a function of the term and can be computed by recursion on the term, with no unification. The rules for variables, abstractions, applications and the first projection are

$$
\frac{\Gamma(x) = A}{\Gamma \vdash x : A} \qquad
\frac{\Gamma, x{:}A \vdash M : B}{\Gamma \vdash \lambda x{:}A.\, M : A \to B} \qquad
\frac{\Gamma \vdash M : A \to B \quad \Gamma \vdash N : A}{\Gamma \vdash M\, N : B} \qquad
\frac{\Gamma \vdash M : A \times B}{\Gamma \vdash \pi_1 M : A}
$$

and the rules for constants, pairs, the second projection and $\star : \mathbf{1}$ are analogous, over the syntax of [`lambda_calculus.syntax`](syntax.qvr.md). A context lists the types of the bound variables, innermost first, so that the de Bruijn index $i$ selects its entry at position $i$.

`Checking(Sig)` takes the types of constants from a `Constants` module `Sig`. Its `type_of` returns the type of a term or a `Rejection`, and its `checks` holds when `type_of` succeeds with a type equal to the goal. `PureChecking` is `Checking(NoConstants)`.

A `Rejection` identifies the premise that failed. `Unbound(i)` reports an index outside the context, `Unlisted(c)` a constant to which `Sig` gives no type, and `Unannotated` a binder whose annotation is omitted. `NotFunction(A)` reports a term of type $A$ in function position when $A$ is not an arrow, `ArgumentMismatch(A, B)` an argument of type $B$ where the domain is $A$, and `NotProduct(A)` a projection from a term whose type $A$ is not a product. When both parts of an application or of a pair are rejected, `type_of` returns the rejection of the left part.

These are the rules of a typing judgment, and QVR can state them as a `judgment` over the syntax. But a compiled judgment runs on the host, through `Program.judgments`, and cannot be called from a QVR computation. Since the logics of [`lambda_calculus`](../lambda_calculus.qvr.md) call their checker from QVR, the checker is the structural recursion below, with one case for the rule of each constructor.

```qvr
# The checker is a structural recursion because each native statement of its rules is refused.
# As a judgment over the syntax Lambda, it compiles to the host and a computation cannot call it
# (quivers-dev/quivers#567). As a deduction over Church terms, an item slot cannot hold a
# Lambda.Term, since the equations beta, first and second of Lambda act on that sort (#638). As a
# deduction over a copy of the term sort in a syntax without equations, the copy cannot annotate
# its binders with Lambda.Type, a sort of another syntax (#569).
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

The first test checks one term for each of five rejections. The annotated self-application $\lambda x{:}a.\, x\, x$ is rejected with `NotFunction(a)`, a projection from an abstraction with `NotProduct`, the application of the identity on $a$ to the identity on $b$ with `ArgumentMismatch`, a free variable with `Unbound(0)`, and a constant under `NoConstants` with `Unlisted("c")`. `Unannotated` is not among them. The second test checks that the annotated identity on $e$ has the type $e \to e$ and does not have the type $e$.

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
