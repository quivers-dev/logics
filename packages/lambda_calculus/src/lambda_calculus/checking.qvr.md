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
# The checker is the derived fold of Lambda.Term into a function from contexts, a computation
# with one clause per constructor, because each statement of its rules as rules is refused. As a
# judgment over the syntax Lambda, it compiles to the host, and a computation cannot call a
# judgment. As a deduction over Church terms, an item slot cannot hold a Lambda.Term, since the
# equations beta, first and second of Lambda act on that sort. As a deduction over a copy of the
# term sort in a syntax without equations, the copy cannot annotate its binders with Lambda.Type,
# a sort of another syntax.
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

#! The type of a term as a function of its context, innermost binder first.
family Typing : Type = D.List[Lambda.Type] -> D.Result[Rejection, Lambda.Type] !{}

export module Checking(Sig : Constants)
    #! The type of a Church term in a context, innermost binder first.
    export define type_of(ctx : D.List[Lambda.Type], t : Lambda.Term) : D.Result[Rejection, Lambda.Type] !{} =
        let typing <- Lambda.Term.fold[Typing](constant, abstraction, application, pair, first, second, star, variable, t)
        typing(ctx)
    where
        define constant(name : String) : Typing !{} =
            return at
        where
            define at(g : D.List[Lambda.Type]) : D.Result[Rejection, Lambda.Type] !{} =
                let found <- Sig.constant_type(name)
                D.option_to_result[Rejection, Lambda.Type](Unlisted(name), found)
        define variable(i : Int) : Typing !{} =
            return at
        where
            define at(g : D.List[Lambda.Type]) : D.Result[Rejection, Lambda.Type] !{} =
                let found <- D.nth[Lambda.Type](g, i)
                D.option_to_result[Rejection, Lambda.Type](Unbound(i), found)
        define star() : Typing !{} =
            return at
        where
            define at(g : D.List[Lambda.Type]) : D.Result[Rejection, Lambda.Type] !{} =
                return D.Ok(Unit)
        define abstraction(a : Lambda.Annotation, body : Typing) : Typing !{} =
            return at
        where
            define at(g : D.List[Lambda.Type]) : D.Result[Rejection, Lambda.Type] !{} =
                case a
                    Given(x) =>
                        let inner <- body(D.Cons(x, g))
                        case inner
                            D.Ok(y) =>
                                return D.Ok(Arrow(x, y))
                            D.Err(e) =>
                                return D.Err(e)
                    Omitted =>
                        return D.Err(Unannotated)
        define application(f : Typing, x : Typing) : Typing !{} =
            return at
        where
            define at(g : D.List[Lambda.Type]) : D.Result[Rejection, Lambda.Type] !{} =
                let left <- f(g)
                let right <- x(g)
                case (left, right)
                    (D.Ok(Arrow(a, b)), D.Ok(tx)) =>
                        let fits <- Lambda.Type.eq(a, tx)
                        if fits then
                            return D.Ok(b)
                        else
                            return D.Err(ArgumentMismatch(a, tx))
                    (D.Ok(tf), D.Ok(_)) =>
                        return D.Err(NotFunction(tf))
                    (D.Err(e), _) =>
                        return D.Err(e)
                    (D.Ok(_), D.Err(e)) =>
                        return D.Err(e)
        define pair(x : Typing, y : Typing) : Typing !{} =
            return at
        where
            define at(g : D.List[Lambda.Type]) : D.Result[Rejection, Lambda.Type] !{} =
                let left <- x(g)
                let right <- y(g)
                case (left, right)
                    (D.Ok(a), D.Ok(b)) =>
                        return D.Ok(Product(a, b))
                    (D.Err(e), _) =>
                        return D.Err(e)
                    (D.Ok(_), D.Err(e)) =>
                        return D.Err(e)
        define first(p : Typing) : Typing !{} =
            return at
        where
            define at(g : D.List[Lambda.Type]) : D.Result[Rejection, Lambda.Type] !{} =
                let inner <- p(g)
                case inner
                    D.Ok(Product(a, _)) =>
                        return D.Ok(a)
                    D.Ok(other) =>
                        return D.Err(NotProduct(other))
                    D.Err(e) =>
                        return D.Err(e)
        define second(p : Typing) : Typing !{} =
            return at
        where
            define at(g : D.List[Lambda.Type]) : D.Result[Rejection, Lambda.Type] !{} =
                let inner <- p(g)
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

# The clause of each constructor at a value: an omitted annotation, a pair with the unit, both
# projections, an index under two binders, the exact types in a mismatch and a non-product, and
# the left rejection reported when both parts of an application or a pair are rejected.
define clauses() : D.List[D.Result[Rejection, Lambda.Type]] !{} =
    let x = Base("a")
    let y = Base("b")
    let ida = Lam(Given(x), Lambda.Term.var(0))
    let idb = Lam(Given(y), Lambda.Term.var(0))
    let both = D.Cons(Product(x, y), D.Nil)
    let omitted <- PureChecking.type_of(D.Nil, Lam(Omitted, Lambda.Term.var(0)))
    let paired <- PureChecking.type_of(D.Nil, Pair(ida, Star))
    let left <- PureChecking.type_of(both, Fst(Lambda.Term.var(0)))
    let right <- PureChecking.type_of(both, Snd(Lambda.Term.var(0)))
    let outer <- PureChecking.type_of(D.Nil, Lam(Given(x), Lam(Given(y), Lambda.Term.var(1))))
    let mismatch <- PureChecking.type_of(D.Nil, App(ida, idb))
    let projection <- PureChecking.type_of(D.Nil, Fst(ida))
    let application <- PureChecking.type_of(D.Nil, App(Lambda.Term.var(0), Const("c")))
    let pair <- PureChecking.type_of(D.Nil, Pair(Const("c"), Lambda.Term.var(0)))
    let late <- PureChecking.type_of(D.Nil, Pair(Star, Lambda.Term.var(0)))
    return D.Cons(omitted, D.Cons(paired, D.Cons(left, D.Cons(right, D.Cons(outer, D.Cons(mismatch, D.Cons(projection, D.Cons(application, D.Cons(pair, D.Cons(late, D.Nil))))))))))

define clauses_expected() : D.List[D.Result[Rejection, Lambda.Type]] !{} =
    let x = Base("a")
    let y = Base("b")
    let omitted : D.Result[Rejection, Lambda.Type] = D.Err(Unannotated)
    let paired : D.Result[Rejection, Lambda.Type] = D.Ok(Product(Arrow(x, x), Unit))
    let left : D.Result[Rejection, Lambda.Type] = D.Ok(x)
    let right : D.Result[Rejection, Lambda.Type] = D.Ok(y)
    let outer : D.Result[Rejection, Lambda.Type] = D.Ok(Arrow(x, Arrow(y, x)))
    let mismatch : D.Result[Rejection, Lambda.Type] = D.Err(ArgumentMismatch(x, Arrow(y, y)))
    let projection : D.Result[Rejection, Lambda.Type] = D.Err(NotProduct(Arrow(x, x)))
    let application : D.Result[Rejection, Lambda.Type] = D.Err(Unbound(0))
    let pair : D.Result[Rejection, Lambda.Type] = D.Err(Unlisted("c"))
    let late : D.Result[Rejection, Lambda.Type] = D.Err(Unbound(0))
    return D.Cons(omitted, D.Cons(paired, D.Cons(left, D.Cons(right, D.Cons(outer, D.Cons(mismatch, D.Cons(projection, D.Cons(application, D.Cons(pair, D.Cons(late, D.Nil))))))))))

test "each constructor's clause gives its type or its rejection" =
    expect clauses() == clauses_expected()

test "the Church checker says why a term has no type" =
    expect church_rejections()

test "the annotated identity has the arrow type and no other" =
    expect identity_checks()
```
