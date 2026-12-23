---
title: "Generalizing undetermined binders"
description: "Naming the inference variables that nothing determines apart from every type variable in use, and annotating each omitted binder with its solved type."
---

Inference may leave the type of an omitted binder undetermined, and the binder must still receive a type. Inference in [`lambda_calculus.typing`](typing.qvr.md) solves the equations of a term with the unifier of [`lambda_calculus.unification`](unification.qvr.md). This module converts a solution back into types and terms of [`lambda_calculus.syntax`](syntax.qvr.md): `lower` names the inference variables that remain in a resolved type, and `annotate` fills the omitted binders of a term.

Elaboration fills each omitted binder with its solved type, so that the result is a Church term whose erasure is the input. A binder's type may contain an inference variable that no equation determines. For instance, in $(\lambda f.\, c)\, (\lambda y.\, y)$ at type $e$, with $c : e$, the type of $y$ is unconstrained. Any type would do, and elaboration gives each such variable a type variable of its own, named apart from every type variable of the context, the goal, the term's annotations and the types of the constants that the term uses. The resulting Church term has the goal type, since the undetermined variables occur in neither the context nor the goal, and so making them rigid preserves every equation that inference solved.

A `Naming` records the names chosen so far for undetermined variables, the names in use and the index of the next candidate. The unexported `fresh` tries the names `t0`, `t1` and so on, starting from that index, and skips the names in use. With $n$ names in use, at most $n$ of the first $n + 1$ candidates are taken, so `fresh` searches only those and always finds one.

`type_names`, `context_names`, `term_names` and `rigid_names` add to an accumulator the type variables of a type, of a context, of the annotations of a term and of an `Inferred` type, and callers use them to build the list of names in use. `lower(t, naming)` expects a resolved type. It sends `Fixed` to `Base` and `Rigid` to `Var`, and it replaces each remaining inference variable by a type variable, reusing the name already chosen for that variable and taking a fresh one otherwise. It returns the type together with the extended naming. These functions are derived folds of the types and terms they are given, apart from `context_names`, which folds `type_names` over the context.

```qvr
import std.data as D
import lambda_calculus.syntax as S
import lambda_calculus.unification as U
open S
open U

# A type, term or inferred type as the step that adds its type variables to
# the names already collected.
family Collect : Type = D.List[String] -> D.List[String] !{}

define keep(acc : D.List[String]) : D.List[String] !{} =
    return acc

define then(x : Collect, y : Collect) : Collect !{} =
    return both
where
    define both(acc : D.List[String]) : D.List[String] !{} =
        let left <- x(acc)
        y(left)

define named(name : String) : Collect !{} =
    return add
where
    define add(acc : D.List[String]) : D.List[String] !{} =
        return D.Cons(name, acc)

export define type_names(t : Lambda.Type, acc : D.List[String]) : D.List[String] !{} =
    let collect <- Lambda.Type.fold[Collect](none, named, then, then, nothing, t)
    collect(acc)
where
    define none(name : String) : Collect !{} =
        return keep
    define nothing() : Collect !{} =
        return keep

export define context_names(ctx : D.List[Lambda.Type], acc : D.List[String]) : D.List[String] !{} =
    D.fold_left[Lambda.Type, D.List[String]](add, acc, ctx)
where
    define add(names : D.List[String], a : Lambda.Type) : D.List[String] !{} =
        type_names(a, names)

export define term_names(t : Lambda.Term, acc : D.List[String]) : D.List[String] !{} =
    let collect <- Lambda.Term.fold[Collect](constant, abstraction, then, then, same, same, nothing, variable, t)
    collect(acc)
where
    define constant(name : String) : Collect !{} =
        return keep
    define abstraction(a : Lambda.Annotation, body : Collect) : Collect !{} =
        case a
            Given(_) =>
                then(annotation, body)
            Omitted =>
                return body
    where
        define annotation(names : D.List[String]) : D.List[String] !{} =
            case a
                Given(ty) =>
                    type_names(ty, names)
                Omitted =>
                    return names
    define same(x : Collect) : Collect !{} =
        return x
    define nothing() : Collect !{} =
        return keep
    define variable(i : Int) : Collect !{} =
        return keep

export define rigid_names(t : Inferred, acc : D.List[String]) : D.List[String] !{} =
    let collect <- Inferred.fold[Collect](none, named, unknown, then, then, nothing, t)
    collect(acc)
where
    define none(name : String) : Collect !{} =
        return keep
    define unknown(n : Variable) : Collect !{} =
        return keep
    define nothing() : Collect !{} =
        return keep

# The first of the names t<k>, t<k + 1>, ... that is not in use, and the
# number after it. The n names in use leave one of t<k>, ..., t<k + n> free:
# the first free one among t<k>, ..., t<k + n - 1>, or else t<k + n>.
define fresh(used : D.List[String], k : Int) : String * Int !{} =
    let n <- D.length[String](used)
    let candidates <- D.range(k, k + n)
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

# An inferred type as its lowering from the names chosen so far.
family Lowering : Type = Naming -> Lambda.Type * Naming !{}

#! A resolved type back to a type, naming each undetermined variable.
export define lower(t : Inferred, naming : Naming) : Lambda.Type * Naming !{} =
    let step <- Inferred.fold[Lowering](fixed, rigid, meta, arrow, product, unit_of, t)
    step(naming)
where
    define fixed(name : String) : Lowering !{} =
        return at
    where
        define at(names : Naming) : Lambda.Type * Naming !{} =
            return (Base(name), names)
    define rigid(name : String) : Lowering !{} =
        return at
    where
        define at(names : Naming) : Lambda.Type * Naming !{} =
            return (Var(name), names)
    define unit_of() : Lowering !{} =
        return at
    where
        define at(names : Naming) : Lambda.Type * Naming !{} =
            return (Unit, names)
    define arrow(a : Lowering, b : Lowering) : Lowering !{} =
        return at
    where
        define at(names : Naming) : Lambda.Type * Naming !{} =
            let (x, first) <- a(names)
            let (y, second) <- b(first)
            return (Arrow(x, y), second)
    define product(a : Lowering, b : Lowering) : Lowering !{} =
        return at
    where
        define at(names : Naming) : Lambda.Type * Naming !{} =
            let (x, first) <- a(names)
            let (y, second) <- b(first)
            return (Product(x, y), second)
    define meta(n : Variable) : Lowering !{} =
        return at
    where
        define at(names : Naming) : Lambda.Type * Naming !{} =
            let Names(table, used, k) = names
            let known <- name_of(table, n)
            case known
                D.Some(name) =>
                    return (Var(name), names)
                D.None =>
                    let (name, next) <- fresh(used, k)
                    return (Var(name), Names(D.Cons((n, name), table), D.Cons(name, used), next))
```

`annotate(t, s, k, naming)` walks the term in the same preorder as `infer` and gives the $n$-th omitted binder, counting from $k$, the lowered type of `Binder(n)` under the solution `s`. It leaves a given annotation in place. It returns the annotated term, the count of omitted binders after the walk and the extended naming.

```qvr
# A term as its annotation from the index of its first omitted binder and the
# names chosen so far.
family Annotating : Type = Int * Naming -> Lambda.Term * Int * Naming !{}

#! The term with the n-th omitted binder annotated by the lowered type of
#! `Binder(n)`, counting from `k`.
export define annotate(t : Lambda.Term, s : Solution, k : Int, naming : Naming) : Lambda.Term * Int * Naming !{} =
    let step <- Lambda.Term.fold[Annotating](constant, abstraction, application, pair, project_first, project_second, star, variable, t)
    step(k, naming)
where
    define leaf(u : Lambda.Term) : Annotating !{} =
        return at
    where
        define at(n : Int, names : Naming) : Lambda.Term * Int * Naming !{} =
            return (u, n, names)
    define constant(name : String) : Annotating !{} =
        leaf(Const(name))
    define star() : Annotating !{} =
        leaf(Star)
    define variable(i : Int) : Annotating !{} =
        leaf(Lambda.Term.var(i))
    define abstraction(a : Lambda.Annotation, body : Annotating) : Annotating !{} =
        return at
    where
        define at(n : Int, names : Naming) : Lambda.Term * Int * Naming !{} =
            case a
                Given(ty) =>
                    let (inner, m, named) <- body(n, names)
                    return (Lam(Given(ty), inner), m, named)
                Omitted =>
                    let solved <- resolve(s, Meta(Binder(n)))
                    let (ty, first) <- lower(solved, names)
                    let (inner, m, named) <- body(n + 1, first)
                    return (Lam(Given(ty), inner), m, named)
    define application(f : Annotating, x : Annotating) : Annotating !{} =
        return at
    where
        define at(n : Int, names : Naming) : Lambda.Term * Int * Naming !{} =
            let (g, m, first) <- f(n, names)
            let (y, l, second) <- x(m, first)
            return (App(g, y), l, second)
    define pair(x : Annotating, y : Annotating) : Annotating !{} =
        return at
    where
        define at(n : Int, names : Naming) : Lambda.Term * Int * Naming !{} =
            let (a, m, first) <- x(n, names)
            let (b, l, second) <- y(m, first)
            return (Pair(a, b), l, second)
    define project_first(p : Annotating) : Annotating !{} =
        return at
    where
        define at(n : Int, names : Naming) : Lambda.Term * Int * Naming !{} =
            let (q, m, named) <- p(n, names)
            return (Fst(q), m, named)
    define project_second(p : Annotating) : Annotating !{} =
        return at
    where
        define at(n : Int, names : Naming) : Lambda.Term * Int * Naming !{} =
            let (q, m, named) <- p(n, names)
            return (Snd(q), m, named)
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

# A fresh name is searched from its index: t0 is free but below 5, and t5 is in use.
test "a fresh name starts at its index" =
    expect fresh(D.Cons("t5", D.Nil), 5) == ("t6", 7)
    expect fresh(D.Cons("t9", D.Nil), 5) == ("t5", 6)

test "lowering names each undetermined variable once, apart from the names in use" =
    expect names_once()
```
