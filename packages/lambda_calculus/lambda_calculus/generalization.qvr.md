---
title: "Generalizing undetermined binders"
description: "Naming the inference variables that nothing determines apart from every type variable in use, and annotating each omitted binder with its solved type."
---

Inference in [`lambda_calculus.typing`](typing.qvr.md) solves the equations of a term with the unifier of
[`lambda_calculus.unification`](unification.qvr.md). This module turns a solution back into types and terms of
[`lambda_calculus.syntax`](syntax.qvr.md): it names the inference variables that remain, and it annotates the omitted
binders of a term.

Elaboration fills each omitted binder with its solved type, so that the result is a Church term whose erasure is the
input. A binder's type may contain an inference variable that nothing determines: in $(\lambda f.\, c)\, (\lambda
y.\, y)$ at type $e$, with $c : e$, the type of $y$ is unconstrained. Any type would do, and elaboration gives each
such variable a new type variable, named apart from every type variable of the context, the goal, the term's
annotations and the types of the constants the term uses. The resulting Church term then has the goal type: the undetermined variables occur neither in the
context nor in the goal, so making them rigid preserves every equation that inference solved.

`fresh` tries the names `t0`, `t1`, ... in order and skips the names in use. Among the first $n + 1$ candidates, at
most $n$ are among the $n$ names in use, so `fresh` searches only those. The other functions recurse on the types and
terms they are given.

```qvr
import std.data as D
import lambda_calculus.syntax as S
import lambda_calculus.unification as U
open S
open U

export define type_names(t : Lambda.Type, acc : D.List[String]) : D.List[String] !{} =
    case t
        Var(name) =>
            return D.Cons(name, acc)
        Arrow(a, b) =>
            let left <- type_names(a, acc)
            type_names(b, left)
        Product(a, b) =>
            let left <- type_names(a, acc)
            type_names(b, left)
        _ =>
            return acc

export define context_names(ctx : D.List[Lambda.Type], acc : D.List[String]) : D.List[String] !{} =
    D.fold_left[Lambda.Type, D.List[String]](add, acc, ctx)
where
    define add(names : D.List[String], a : Lambda.Type) : D.List[String] !{} =
        type_names(a, names)

export define term_names(t : Lambda.Term, acc : D.List[String]) : D.List[String] !{} =
    case t
        Lam(Given(a), body) =>
            let more <- type_names(a, acc)
            term_names(body, more)
        Lam(Omitted, body) =>
            term_names(body, acc)
        App(f, x) =>
            let left <- term_names(f, acc)
            term_names(x, left)
        Pair(a, b) =>
            let left <- term_names(a, acc)
            term_names(b, left)
        Fst(p) =>
            term_names(p, acc)
        Snd(p) =>
            term_names(p, acc)
        _ =>
            return acc

export define rigid_names(t : Inferred, acc : D.List[String]) : D.List[String] !{} =
    case t
        Rigid(name) =>
            return D.Cons(name, acc)
        ArrowOf(a, b) =>
            let left <- rigid_names(a, acc)
            rigid_names(b, left)
        ProductOf(a, b) =>
            let left <- rigid_names(a, acc)
            rigid_names(b, left)
        _ =>
            return acc

# The first of the names t<k>, t<k + 1>, ... that is not in use, and the
# number after it. Among the first n + 1 candidates at most n are in use.
define fresh(used : D.List[String], k : Int) : String * Int !{} =
    let n <- D.length[String](used)
    let candidates <- D.range(k, k + n + 1)
    let found <- D.find[Int](unused, candidates)
    # `found` is never empty: among n + 1 candidates one is unused.
    let i <- D.option_get_or[Int](found, k + n)
    let label <- D.show_int(i)
    return ("t" + label, i + 1)
where
    define unused(i : Int) : Bool !{} =
        let label <- D.show_int(i)
        let taken <- D.member[String](D.eq_string, "t" + label, used)
        return not taken

#! Names chosen so far for undetermined variables, the names in use, and the
#! next candidate.
export family Naming : Type
    constructor Names : D.List[Variable * String] * D.List[String] * Int -> Naming

define name_of(table : D.List[Variable * String], n : Variable) : D.Option[String] !{} =
    D.lookup[Variable, String](same_variable, n, table)

#! A resolved type back to a type, naming each undetermined variable.
export define lower(t : Inferred, naming : Naming) : Lambda.Type * Naming !{} =
    case t
        Fixed(name) =>
            return (Base(name), naming)
        Rigid(name) =>
            return (Var(name), naming)
        UnitOf =>
            return (Unit, naming)
        ArrowOf(a, b) =>
            let (x, first) <- lower(a, naming)
            let (y, second) <- lower(b, first)
            return (Arrow(x, y), second)
        ProductOf(a, b) =>
            let (x, first) <- lower(a, naming)
            let (y, second) <- lower(b, first)
            return (Product(x, y), second)
        Meta(n) =>
            let Names(table, used, k) = naming
            let known <- name_of(table, n)
            case known
                D.Some(name) =>
                    return (Var(name), naming)
                D.None =>
                    let (name, next) <- fresh(used, k)
                    return (Var(name), Names(D.Cons((n, name), table), D.Cons(name, used), next))
```

`annotate` walks the term in the same preorder as `infer` and gives the $n$-th omitted binder the lowered type of
`Binder(n)`. It recurses on the term.

```qvr
#! The term with the n-th omitted binder annotated by the lowered type of
#! `Binder(n)`, counting from `k`.
export define annotate(t : Lambda.Term, s : Solution, k : Int, naming : Naming) : Lambda.Term * Int * Naming !{} =
    case t
        Lam(Given(a), body) =>
            let (inner, n, named) <- annotate(body, s, k, naming)
            return (Lam(Given(a), inner), n, named)
        Lam(Omitted, body) =>
            let solved <- resolve(s, Meta(Binder(k)))
            let (a, first) <- lower(solved, naming)
            let (inner, n, named) <- annotate(body, s, k + 1, first)
            return (Lam(Given(a), inner), n, named)
        App(f, x) =>
            let (g, n, first) <- annotate(f, s, k, naming)
            let (y, m, second) <- annotate(x, s, n, first)
            return (App(g, y), m, second)
        Pair(a, b) =>
            let (x, n, first) <- annotate(a, s, k, naming)
            let (y, m, second) <- annotate(b, s, n, first)
            return (Pair(x, y), m, second)
        Fst(p) =>
            let (q, n, named) <- annotate(p, s, k, naming)
            return (Fst(q), n, named)
        Snd(p) =>
            let (q, n, named) <- annotate(p, s, k, naming)
            return (Snd(q), n, named)
        _ =>
            return (t, k, naming)
```

## Tests

`fresh` skips the names in use, wherever they occur in the list, and `lower` names the undetermined variables in the
order it meets them, giving one variable one name.

```qvr
define skips() : Bool !{} =
    let (name, next) <- fresh(D.Cons("t2", D.Cons("t0", D.Cons("t1", D.Nil))), 0)
    return name == "t3" && next == 4

define names_once() : Bool !{} =
    let x = Meta(Binder(0))
    let y = Meta(Fresh(0))
    let (ty, _) <- lower(ArrowOf(x, ArrowOf(y, x)), Names(D.Nil, D.Cons("t0", D.Nil), 0))
    Lambda.Type.eq(ty, Arrow(Var("t1"), Arrow(Var("t2"), Var("t1"))))

test "a fresh name skips the names in use" =
    expect skips()

test "lowering names each undetermined variable once, apart from the names in use" =
    expect names_once()
```
