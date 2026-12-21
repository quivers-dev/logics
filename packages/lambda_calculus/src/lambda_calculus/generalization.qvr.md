---
title: "Generalizing undetermined binders"
description: "Naming the inference variables that nothing determines apart from every type variable in use, and annotating each omitted binder with its solved type."
---

Inference may leave the type of an omitted binder undetermined, and the binder must still receive a type. Inference in [`lambda_calculus.typing`](typing.qvr.md) solves the equations of a term with the unifier of [`lambda_calculus.unification`](unification.qvr.md). This module converts a solution back into types and terms of [`lambda_calculus.syntax`](syntax.qvr.md): `lower` names the inference variables that remain in a resolved type, and `annotate` fills the omitted binders of a term.

Elaboration fills each omitted binder with its solved type, so that the result is a Church term whose erasure is the input. A binder's type may contain an inference variable that no equation determines. For instance, in $(\lambda f.\, c)\, (\lambda y.\, y)$ at type $e$, with $c : e$, the type of $y$ is unconstrained. Any type would do, and elaboration gives each such variable a type variable of its own, named apart from every type variable of the context, the goal, the term's annotations and the types of the constants that the term uses. The resulting Church term has the goal type, since the undetermined variables occur in neither the context nor the goal, and so making them rigid preserves every equation that inference solved.

A `Naming` records the names chosen so far for undetermined variables, the names in use and the index of the next candidate. The unexported `fresh` tries the names `t0`, `t1` and so on, starting from that index, and skips the names in use. With $n$ names in use, at most $n$ of the first $n + 1$ candidates are taken, so `fresh` searches only those and always finds one.

`type_names`, `context_names`, `term_names` and `rigid_names` add to an accumulator the type variables of a type, of a context, of the annotations of a term and of an `Inferred` type, and callers use them to build the list of names in use. `lower(t, naming)` expects a resolved type. It sends `Fixed` to `Base` and `Rigid` to `Var`, and it replaces each remaining inference variable by a type variable, reusing the name already chosen for that variable and taking a fresh one otherwise. It returns the type together with the extended naming. These functions recurse on the types and terms they are given, apart from `context_names`, which folds `type_names` over the context.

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
# `found` is never empty: among n + 1 candidates one is unused.
define fresh(used : D.List[String], k : Int) : String * Int !{} =
    let n <- D.length[String](used)
    let candidates <- D.range(k, k + n + 1)
    let found <- D.find[Int](unused, candidates)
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

`annotate(t, s, k, naming)` walks the term in the same preorder as `infer` and gives the $n$-th omitted binder, counting from $k$, the lowered type of `Binder(n)` under the solution `s`. It leaves a given annotation in place. It returns the annotated term, the count of omitted binders after the walk and the extended naming.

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

The first test calls `fresh` from index 0 with `t2`, `t0` and `t1` in use, in that order, and checks that it returns `t3` and the next index 4. The names in use are thus skipped wherever they occur in the list, at least on this instance. The second test lowers $?x \to (?y \to ?x)$ with `t0` in use and checks the result $t_1 \to (t_2 \to t_1)$, in which the variables are named in the order `lower` meets them and each variable receives one name.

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
