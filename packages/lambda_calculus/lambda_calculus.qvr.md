---
title: "The simply typed lambda calculus"
description: "Checks Church terms, infers principal types for Curry terms, normalizes, and searches for proofs, reading types as intuitionistic formulas."
---

The simply typed lambda calculus of [Church (1940)](https://doi.org/10.2307/2266170) has two readings. Read as a
programming language, its terms reduce to normal forms. Read as a logic, a type is a formula, a context of types is a
list of premises, and a term of type $A$ in context $\Gamma$ is a proof of $\Gamma \vdash A$. This module gives both
readings, with products and a unit type, so that the logic is intuitionistic logic of implication, conjunction and
truth.

A term may carry the type of each bound variable on its binder, as in Church's formulation, or leave it out, as in
Curry's. Both are terms of one syntax: a binder carries an annotation that is given or omitted. A *Church term* has
every binder annotated and is checked by a structural recursion that needs no unification. A *Curry term* has no
annotation and is checked by type inference. The two logics `Church` and `Curry` differ only in which terms they take
as proofs, and erasure and elaboration translate proofs between them.

## Syntax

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

```qvr
import std.data as D
import logic as L
import logic.translation as T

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

#! The types of the constants a term may use: a signature in the sense of
#! the typed lambda calculus. A type variable in a constant's type is rigid.
export signature Constants
    define constant_type(name : String) : D.Option[Lambda.Type] !{}

#! A signature with no constants.
export module NoConstants : Constants
    export define constant_type(name : String) : D.Option[Lambda.Type] !{} =
        return D.None
```

`erase` removes every annotation. `annotated` says whether every binder is annotated and `plain` whether none is.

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

## Checking Church terms

A Church term has one type in a context, computed by recursion on the term:

$$
\frac{\Gamma(x) = A}{\Gamma \vdash x : A} \qquad
\frac{\Gamma, x{:}A \vdash M : B}{\Gamma \vdash \lambda x{:}A.\, M : A \to B} \qquad
\frac{\Gamma \vdash M : A \to B \quad \Gamma \vdash N : A}{\Gamma \vdash M\, N : B} \qquad
\frac{\Gamma \vdash M : A \times B}{\Gamma \vdash \pi_1 M : A}
$$

and likewise for constants, pairs, the second projection and $\star : \mathbf{1}$. A context lists the types of the
bound variables, innermost first. `type_of` returns the type or the reason there is none, and `checks` compares the
type with a goal. Both recurse on the term.

```qvr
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
```

## Inference for Curry terms

A term with omitted annotations is typed by inference: each omitted binder, application and projection gets an
*inference variable* $?n$ for its unknown type, the typing rules give equations between types, and unification
([Robinson, 1965](https://doi.org/10.1145/321250.321253)) solves them. Inference variables are a separate constructor
of `Inferred`, the family of types during inference, so they are distinct from every type variable by construction.
A type variable of the context, the goal or a constant becomes `Rigid` and unifies only with itself or with an
inference variable.

A substitution binds inference variables to types and is kept *idempotent*: no bound variable occurs in any binding.
Applying it is a single recursion on the type. `extend` keeps it idempotent: the new binding $?n \mapsto A$ has $A$
already resolved and free of $?n$ (the occurs check), and $A$ replaces $?n$ in every earlier binding.

Unification is not structural. Each call either binds an inference variable, which lowers the number of unbound
inference variables, or recurses on the immediate parts of two resolved types, which lowers their size and binds
nothing; the pair (unbound variables, size) decreases lexicographically, so unification terminates.

```qvr
#! An inference variable: `Binder(n)` is the type of the n-th omitted binder
#! of a term in preorder; `Fresh(n)` is the n-th of the variables that
#! applications and projections introduce, numbered in the order inference
#! creates them.
export family Variable : Type deriving (Eq, Show)
    constructor Binder : Int -> Variable
    constructor Fresh : Int -> Variable

#! Types during inference.
export family Inferred : Type
    constructor Fixed : String -> Inferred
    constructor Rigid : String -> Inferred
    constructor Meta : Variable -> Inferred
    constructor ArrowOf : Inferred * Inferred -> Inferred
    constructor ProductOf : Inferred * Inferred -> Inferred
    constructor UnitOf : Inferred

#! Why a term has no type, or not the type asked for.
export family Problem : Type
    constructor FreeVariable : Int -> Problem
    constructor UnknownConstant : String -> Problem
    constructor Clash : Inferred * Inferred -> Problem
    constructor Cyclic : Variable * Inferred -> Problem

family InferenceProblem : Type = Problem

#! An idempotent substitution of types for inference variables.
export family Solution : Type
    constructor Solved : D.List[Variable * Inferred] -> Solution

#! A type with its type variables made rigid.
export define lift(t : Lambda.Type) : Inferred !{} =
    case t
        Base(name) =>
            return Fixed(name)
        Var(name) =>
            return Rigid(name)
        Arrow(a, b) =>
            let x <- lift(a)
            let y <- lift(b)
            return ArrowOf(x, y)
        Product(a, b) =>
            let x <- lift(a)
            let y <- lift(b)
            return ProductOf(x, y)
        Unit =>
            return UnitOf

define bound(bindings : D.List[Variable * Inferred], n : Variable) : D.Option[Inferred] !{} =
    case bindings
        D.Nil =>
            return D.None
        D.Cons((m, t), rest) =>
            if m == n then
                return D.Some(t)
            else
                bound(rest, n)

#! Apply a substitution to a type.
export define resolve(s : Solution, t : Inferred) : Inferred !{} =
    case t
        Meta(n) =>
            let Solved(bindings) = s
            let found <- bound(bindings, n)
            case found
                D.Some(u) =>
                    return u
                D.None =>
                    return t
        ArrowOf(a, b) =>
            let x <- resolve(s, a)
            let y <- resolve(s, b)
            return ArrowOf(x, y)
        ProductOf(a, b) =>
            let x <- resolve(s, a)
            let y <- resolve(s, b)
            return ProductOf(x, y)
        _ =>
            return t

define occurs(n : Variable, t : Inferred) : Bool !{} =
    case t
        Meta(m) =>
            return m == n
        ArrowOf(a, b) =>
            let x <- occurs(n, a)
            let y <- occurs(n, b)
            return x || y
        ProductOf(a, b) =>
            let x <- occurs(n, a)
            let y <- occurs(n, b)
            return x || y
        _ =>
            return false

define replace(n : Variable, value : Inferred, t : Inferred) : Inferred !{} =
    case t
        Meta(m) =>
            if m == n then
                return value
            else
                return t
        ArrowOf(a, b) =>
            let x <- replace(n, value, a)
            let y <- replace(n, value, b)
            return ArrowOf(x, y)
        ProductOf(a, b) =>
            let x <- replace(n, value, a)
            let y <- replace(n, value, b)
            return ProductOf(x, y)
        _ =>
            return t

define extend(s : Solution, n : Variable, value : Inferred) : Solution !{} =
    let Solved(bindings) = s
    let updated <- each(bindings)
    return Solved(D.Cons((n, value), updated))
where
    define each(rest : D.List[Variable * Inferred]) : D.List[Variable * Inferred] !{} =
        case rest
            D.Nil =>
                return D.Nil
            D.Cons((m, t), more) =>
                let u <- replace(n, value, t)
                let tail <- each(more)
                return D.Cons((m, u), tail)

#! The most general extension of `s` that equates `a` and `b`.
export define unify(a : Inferred, b : Inferred, s : Solution) : D.Result[Problem, Solution] !{} =
    let x <- resolve(s, a)
    let y <- resolve(s, b)
    case (x, y)
        (Meta(m), Meta(n)) =>
            if m == n then
                return D.Ok(s)
            else
                let u <- extend(s, m, y)
                return D.Ok(u)
        (Meta(m), _) =>
            bind(m, y)
        (_, Meta(n)) =>
            bind(n, x)
        (Fixed(p), Fixed(q)) =>
            if p == q then
                return D.Ok(s)
            else
                return D.Err(Clash(x, y))
        (Rigid(p), Rigid(q)) =>
            if p == q then
                return D.Ok(s)
            else
                return D.Err(Clash(x, y))
        (UnitOf, UnitOf) =>
            return D.Ok(s)
        (ArrowOf(p, q), ArrowOf(r, t)) =>
            both(p, r, q, t)
        (ProductOf(p, q), ProductOf(r, t)) =>
            both(p, r, q, t)
        _ =>
            return D.Err(Clash(x, y))
where
    define bind(n : Variable, t : Inferred) : D.Result[Problem, Solution] !{} =
        let cyclic <- occurs(n, t)
        if cyclic then
            return D.Err(Cyclic(n, t))
        else
            let u <- extend(s, n, t)
            return D.Ok(u)
    define both(p : Inferred, r : Inferred, q : Inferred, t : Inferred) : D.Result[Problem, Solution] !{} =
        let first <- unify(p, r, s)
        case first
            D.Ok(u) =>
                unify(q, t, u)
            D.Err(e) =>
                return D.Err(e)
```

Inference follows the term. The $n$-th omitted binder in preorder (a binder before its body, a function before its
argument) gets the variable `Binder(n)`. The `Fresh` variables are numbered by a counter that inference threads through
the term: an application first infers its function and its argument, then takes one variable for its result, and a
projection first infers the pair, then takes two, one for each component. Thus no two of these variables are equal, and elaboration reads the type of each omitted binder from the solution by its
position alone.

```qvr
#! The state of inference: a type, a substitution, the number of omitted
#! binders met so far, and the next unused `Fresh` variable.
export family Inference : Type
    constructor Typed : Inferred * Solution * Int * Int -> Inference
    constructor Untypable : Problem -> Inference
```

## Generalizing undetermined binders

Elaboration fills each omitted binder with its solved type, so that the result is a Church term whose erasure is the
input. A binder's type may contain an inference variable that nothing determines: in $(\lambda f.\, c)\, (\lambda
y.\, y)$ at type $e$, with $c : e$, the type of $y$ is unconstrained. Any type would do, and elaboration gives each
such variable a new type variable, named apart from every type variable of the context, the goal, the term's
annotations and the types of the constants the term uses. The resulting Church term then has the goal type: the undetermined variables occur neither in the
context nor in the goal, so making them rigid preserves every equation that inference solved.

`fresh` tries the names `t0`, `t1`, ... in order and skips the names in use. It skips at most as many names as are in
use, so it terminates.

```qvr
define type_names(t : Lambda.Type, acc : D.List[String]) : D.List[String] !{} =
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

define context_names(ctx : D.List[Lambda.Type], acc : D.List[String]) : D.List[String] !{} =
    case ctx
        D.Nil =>
            return acc
        D.Cons(a, rest) =>
            let more <- type_names(a, acc)
            context_names(rest, more)

define term_names(t : Lambda.Term, acc : D.List[String]) : D.List[String] !{} =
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

define rigid_names(t : Inferred, acc : D.List[String]) : D.List[String] !{} =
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

define fresh(used : D.List[String], k : Int) : String * Int !{} =
    let label <- D.show_int(k)
    let name = "t" + label
    let taken <- D.member[String](D.eq_string, name, used)
    if taken then
        fresh(used, k + 1)
    else
        return (name, k + 1)

#! Names chosen so far for undetermined variables, the names in use, and the
#! next candidate.
family Naming : Type
    constructor Names : D.List[Variable * String] * D.List[String] * Int -> Naming

define name_of(table : D.List[Variable * String], n : Variable) : D.Option[String] !{} =
    case table
        D.Nil =>
            return D.None
        D.Cons((m, name), rest) =>
            if m == n then
                return D.Some(name)
            else
                name_of(rest, n)

# A resolved type back to a type, naming each undetermined variable.
define lower(t : Inferred, naming : Naming) : Lambda.Type * Naming !{} =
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
define annotate(t : Lambda.Term, s : Solution, k : Int, naming : Naming) : Lambda.Term * Int * Naming !{} =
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

## Reduction

One step of reduction contracts a redex:

$$
(\lambda x.\, M)\, N \to M[N/x], \qquad \pi_1 \langle M, N \rangle \to M, \qquad \pi_2 \langle M, N \rangle \to N.
$$

`step` contracts the leftmost outermost redex, by recursion on the term. On an untyped term, repeated steps need not
end: $\Omega = (\lambda x.\, x\, x)\, (\lambda x.\, x\, x)$ steps to itself. Two normalizers guard against this.

- `reduce(n, M)` takes at most $n$ steps and says whether it reached a normal form. It recurses on $n$. Leftmost
  outermost reduction reaches the normal form of every term that has one, given enough steps.
- `Typing.normalize(Γ, M)` first infers a type for $M$ and refuses a term without one. Every typable term is strongly
  normalizing, so the steps that follow end. Strong normalization of the simply typed lambda calculus is the theorem
  of [Tait (1967)](https://doi.org/10.2307/2271658); his method of reducibility extends to products and the unit type,
  and it covers Curry terms, since a Curry typing with type variables is a typing with base types. Constants have no
  reduction rules here, so they do not affect it.

```qvr
#! The result of a bounded normalization: a normal form, or the term reached
#! when the steps ran out.
export family Normalization : Type
    constructor Reached : Lambda.Term -> Normalization
    constructor Unfinished : Lambda.Term -> Normalization

#! One leftmost outermost step, if `t` has a redex.
export define step(t : Lambda.Term) : D.Option[Lambda.Term] !{} =
    case t
        App(f, x) =>
            case f
                Lam(_, body) =>
                    let u <- Lambda.Term.instantiate.Term(body, x)
                    return D.Some(u)
                _ =>
                    let left <- step(f)
                    case left
                        D.Some(g) =>
                            return D.Some(App(g, x))
                        D.None =>
                            let right <- step(x)
                            case right
                                D.Some(y) =>
                                    return D.Some(App(f, y))
                                D.None =>
                                    return D.None
        Fst(p) =>
            case p
                Pair(a, _) =>
                    return D.Some(a)
                _ =>
                    let inner <- step(p)
                    case inner
                        D.Some(q) =>
                            return D.Some(Fst(q))
                        D.None =>
                            return D.None
        Snd(p) =>
            case p
                Pair(_, b) =>
                    return D.Some(b)
                _ =>
                    let inner <- step(p)
                    case inner
                        D.Some(q) =>
                            return D.Some(Snd(q))
                        D.None =>
                            return D.None
        Pair(a, b) =>
            let left <- step(a)
            case left
                D.Some(x) =>
                    return D.Some(Pair(x, b))
                D.None =>
                    let right <- step(b)
                    case right
                        D.Some(y) =>
                            return D.Some(Pair(a, y))
                        D.None =>
                            return D.None
        Lam(a, body) =>
            let inner <- step(body)
            case inner
                D.Some(b) =>
                    return D.Some(Lam(a, b))
                D.None =>
                    return D.None
        _ =>
            return D.None

#! At most `fuel` leftmost outermost steps.
export define reduce(fuel : Int, t : Lambda.Term) : Normalization !{} =
    let next <- step(t)
    case next
        D.None =>
            return Reached(t)
        D.Some(u) =>
            if fuel <= 0 then
                return Unfinished(t)
            else
                reduce(fuel - 1, u)

# Called only on typable terms, which are strongly normalizing.
define normal_form(t : Lambda.Term) : Lambda.Term !{} =
    let next <- step(t)
    case next
        D.None =>
            return t
        D.Some(u) =>
            normal_form(u)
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
        case ctx
            D.Nil =>
                return D.Nil
            D.Cons(a, rest) =>
                let x <- lift(a)
                let more <- lift_all(rest)
                return D.Cons(x, more)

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

#! Checking without constants.
export module PureChecking = Checking(NoConstants)
```

## Inhabitation

Read as a logic, $\Gamma \vdash A$ holds when some term has type $A$ in $\Gamma$. `inhabit` searches for a Church term
by *uniform proofs* ([Miller, Nadathur, Pfenning and Scedrov, 1991](https://doi.org/10.1016/0168-0072(91)90068-W)): a
goal $A \to B$ is proved by a binder, $A \times B$ by a pair and $\mathbf{1}$ by $\star$, and an atomic goal by a
hypothesis followed by a *spine* of eliminations (applications to proved arguments, and projections) that ends in the
goal. Uniform proofs are complete for the intuitionistic logic of $\to$, $\times$ and $\mathbf{1}$.

A branch of the search that meets a goal it is already pursuing in a context with the same set of types is
abandoned. This loses no proof: the shortest proof never repeats a judgment along a branch, since the proof of the lower occurrence could replace that of the upper one. Every type in a context or goal on a branch is a subformula of the judgment searched, so
there are finitely many such judgments; each call adds a new one to the branch, and the number not yet on it
decreases. The search thus terminates, and decides inhabitation.

```qvr
#! The outcome of proof search: a Church term, or none.
export family Search : Type
    constructor Found : Lambda.Term -> Search
    constructor Empty : Search

family Elimination : Type
    constructor ApplyTo : Lambda.Type -> Elimination
    constructor First : Elimination
    constructor Second : Elimination

define prefix_all(e : Elimination, spines : D.List[D.List[Elimination]]) : D.List[D.List[Elimination]] !{} =
    case spines
        D.Nil =>
            return D.Nil
        D.Cons(s, rest) =>
            let more <- prefix_all(e, rest)
            return D.Cons(D.Cons(e, s), more)

# The spines that lead from a hypothesis of type `h` to the atomic goal.
define spines(h : Lambda.Type, goal : Lambda.Type) : D.List[D.List[Elimination]] !{} =
    let same <- Lambda.Type.eq(h, goal)
    let deeper <- below(h, goal)
    if same then
        return D.Cons(D.Nil, deeper)
    else
        return deeper

define below(h : Lambda.Type, goal : Lambda.Type) : D.List[D.List[Elimination]] !{} =
    case h
        Arrow(a, b) =>
            let later <- spines(b, goal)
            prefix_all(ApplyTo(a), later)
        Product(a, b) =>
            let left <- spines(a, goal)
            let right <- spines(b, goal)
            let xs <- prefix_all(First, left)
            let ys <- prefix_all(Second, right)
            D.append[D.List[Elimination]](xs, ys)
        _ =>
            return D.Nil

define member_type(t : Lambda.Type, xs : D.List[Lambda.Type]) : Bool !{} =
    case xs
        D.Nil =>
            return false
        D.Cons(x, rest) =>
            let same <- Lambda.Type.eq(t, x)
            if same then
                return true
            else
                member_type(t, rest)

define subset(xs : D.List[Lambda.Type], ys : D.List[Lambda.Type]) : Bool !{} =
    case xs
        D.Nil =>
            return true
        D.Cons(x, rest) =>
            let here <- member_type(x, ys)
            if here then
                subset(rest, ys)
            else
                return false

define repeated(ctx : D.List[Lambda.Type], goal : Lambda.Type, seen : D.List[D.List[Lambda.Type] * Lambda.Type]) : Bool !{} =
    case seen
        D.Nil =>
            return false
        D.Cons((c, g), rest) =>
            let same_goal <- Lambda.Type.eq(goal, g)
            let one <- subset(ctx, c)
            let two <- subset(c, ctx)
            if same_goal && one && two then
                return true
            else
                repeated(ctx, goal, rest)

#! Search for a Church term of type `goal` in `ctx`, innermost first.
export define inhabit(ctx : D.List[Lambda.Type], goal : Lambda.Type, seen : D.List[D.List[Lambda.Type] * Lambda.Type]) : Search !{} =
    let loop <- repeated(ctx, goal, seen)
    if loop then
        return Empty
    else
        let path = D.Cons((ctx, goal), seen)
        case goal
            Arrow(a, b) =>
                let body <- inhabit(D.Cons(a, ctx), b, path)
                case body
                    Found(t) =>
                        return Found(Lam(Given(a), t))
                    Empty =>
                        return Empty
            Product(a, b) =>
                let left <- inhabit(ctx, a, path)
                case left
                    Found(x) =>
                        let right <- inhabit(ctx, b, path)
                        case right
                            Found(y) =>
                                return Found(Pair(x, y))
                            Empty =>
                                return Empty
                    Empty =>
                        return Empty
            Unit =>
                return Found(Star)
            _ =>
                heads(ctx, ctx, 0, goal, path)

define heads(ctx : D.List[Lambda.Type], rest : D.List[Lambda.Type], i : Int, goal : Lambda.Type, path : D.List[D.List[Lambda.Type] * Lambda.Type]) : Search !{} =
    case rest
        D.Nil =>
            return Empty
        D.Cons(h, more) =>
            let options <- spines(h, goal)
            let found <- try_spines(ctx, Lambda.Term.var(i), options, path)
            case found
                Found(t) =>
                    return Found(t)
                Empty =>
                    heads(ctx, more, i + 1, goal, path)

define try_spines(ctx : D.List[Lambda.Type], head : Lambda.Term, options : D.List[D.List[Elimination]], path : D.List[D.List[Lambda.Type] * Lambda.Type]) : Search !{} =
    case options
        D.Nil =>
            return Empty
        D.Cons(spine, more) =>
            let found <- follow(ctx, head, spine, path)
            case found
                Found(t) =>
                    return Found(t)
                Empty =>
                    try_spines(ctx, head, more, path)

define follow(ctx : D.List[Lambda.Type], head : Lambda.Term, spine : D.List[Elimination], path : D.List[D.List[Lambda.Type] * Lambda.Type]) : Search !{} =
    case spine
        D.Nil =>
            return Found(head)
        D.Cons(ApplyTo(a), rest) =>
            let arg <- inhabit(ctx, a, path)
            case arg
                Found(t) =>
                    follow(ctx, App(head, t), rest, path)
                Empty =>
                    return Empty
        D.Cons(First, rest) =>
            follow(ctx, Fst(head), rest, path)
        D.Cons(Second, rest) =>
            follow(ctx, Snd(head), rest, path)
```

## Set models

A set model gives each base type and type variable a finite set, of which only the size matters, and interprets
$A \to B$ as the functions from $A$ to $B$, $A \times B$ as pairs and $\mathbf{1}$ as a one-element set:

$$
|A \to B| = |B|^{|A|}, \qquad |A \times B| = |A|\,|B|, \qquad |\mathbf{1}| = 1.
$$

A type with a base type or type variable that the model does not list has no value in it. $\Gamma \vdash A$ is
satisfied in a model when there is a function from the product of the premises to $A$, that is, when some premise is
empty or $A$ is not. Every provable judgment is satisfied in every set model. The converse fails: Peirce's law
$((a \to b) \to a) \to a$ is satisfied in every set model and has no proof.

```qvr
#! The sizes of base types and of type variables.
export family Sizes : Type
    constructor Sized : D.List[String * Int] * D.List[String * Int] -> Sizes

define size_of(entries : D.List[String * Int], name : String) : D.Option[Int] !{} =
    case entries
        D.Nil =>
            return D.None
        D.Cons((n, k), rest) =>
            if n == name then
                return D.Some(k)
            else
                size_of(rest, name)

define power(b : Int, e : Int) : Int !{} =
    if e <= 0 then
        return 1
    else
        let r <- power(b, e - 1)
        return b * r

#! The size of the set a type denotes, if the model gives one.
export define cardinality(m : Sizes, t : Lambda.Type) : D.Option[Int] !{} =
    let Sized(bases, variables) = m
    case t
        Base(name) =>
            size_of(bases, name)
        Var(name) =>
            size_of(variables, name)
        Unit =>
            return D.Some(1)
        Arrow(a, b) =>
            let x <- cardinality(m, a)
            let y <- cardinality(m, b)
            case (x, y)
                (D.Some(i), D.Some(j)) =>
                    let k <- power(j, i)
                    return D.Some(k)
                _ =>
                    return D.None
        Product(a, b) =>
            let x <- cardinality(m, a)
            let y <- cardinality(m, b)
            case (x, y)
                (D.Some(i), D.Some(j)) =>
                    return D.Some(i * j)
                _ =>
                    return D.None

#! Satisfaction of a judgment in a set model.
export define satisfied(m : Sizes, premises : D.List[Lambda.Type], conclusion : Lambda.Type) : L.Status !{} =
    let c <- cardinality(m, conclusion)
    case c
        D.None =>
            return L.NoValue
        D.Some(n) =>
            each(premises, n > 0, false)
where
    define each(rest : D.List[Lambda.Type], inhabited : Bool, empty : Bool) : L.Status !{} =
        case rest
            D.Nil =>
                if empty || inhabited then
                    return L.Satisfied
                else
                    return L.Unsatisfied
            D.Cons(a, more) =>
                let k <- cardinality(m, a)
                case k
                    D.None =>
                        return L.NoValue
                    D.Some(j) =>
                        each(more, inhabited, empty || j == 0)
```

## Two logics

`Logic(P)` is the calculus read as a logic, with the proofs and checker of a discipline `P`: formulas are types,
contexts are lists of types, the verdict is the outcome of inhabitation search, and the models are set models. Search
decides inhabitation, so a verdict is refuted exactly when search finds nothing. The witness of a verdict is the term
found, as a proof of the discipline. The checker of each discipline shares no code with search.

- `Church` takes annotated terms as proofs and checks them with `Checking.checks`.
- `Curry` takes bare terms as proofs and checks them with `Typing.has_type`.

```qvr
#! Which terms are proofs, how they are checked, and how a found Church term
#! becomes one.
export signature Discipline
    define check(ctx : D.List[Lambda.Type], t : Lambda.Term, goal : Lambda.Type) : Bool !{}
    define proof_of(t : Lambda.Term) : Lambda.Term !{}

family TypeFormula : Type = Lambda.Type

#! Equality of types.
export module TypeEquality : L.Equality
    export family Formula : Type = TypeFormula
    export define same_formula(a : Lambda.Type, b : Lambda.Type) : Bool !{} =
        Lambda.Type.eq(a, b)

#! The calculus as a logic with the proofs of a discipline.
export module Logic(P : Discipline)
    module Lists = L.ListContexts(TypeEquality)
    export family Formula : Type = TypeFormula
    export family Context : Type = D.List[Lambda.Type]
    export family Verdict : Type = Search
    export family Proof : Type = Lambda.Term
    export family Model : Type = Sizes
    export family Value : Type = D.Option[Int]

    export define same_formula(a : Lambda.Type, b : Lambda.Type) : Bool !{} =
        Lambda.Type.eq(a, b)

    export define entails(premises : D.List[Lambda.Type], conclusion : Lambda.Type) : Search !{} =
        inhabit(premises, conclusion, D.Nil)

    export define holds(v : Search) : Bool !{} =
        case v
            Found(_) =>
                return true
            Empty =>
                return false

    export define refuted(v : Search) : Bool !{} =
        case v
            Found(_) =>
                return false
            Empty =>
                return true

    export define witness(v : Search) : D.Option[Lambda.Term] !{} =
        case v
            Found(t) =>
                let p <- P.proof_of(t)
                return D.Some(p)
            Empty =>
                return D.None

    export define check(premises : D.List[Lambda.Type], proof : Lambda.Term, conclusion : Lambda.Type) : Bool !{} =
        P.check(premises, proof, conclusion)

    export define single(a : Lambda.Type) : D.List[Lambda.Type] !{} =
        Lists.single(a)

    export define weakenings(g : D.List[Lambda.Type], a : Lambda.Type) : D.List[D.List[Lambda.Type]] !{} =
        Lists.weakenings(g, a)

    export define cuts(outer : D.List[Lambda.Type], a : Lambda.Type, inner : D.List[Lambda.Type]) : D.List[D.List[Lambda.Type]] !{} =
        Lists.cuts(outer, a, inner)

    export define value(m : Sizes, a : Lambda.Type) : D.Option[Int] !{} =
        cardinality(m, a)

    export define satisfies(m : Sizes, premises : D.List[Lambda.Type], conclusion : Lambda.Type) : L.Status !{} =
        satisfied(m, premises, conclusion)

#! Annotated terms as proofs.
export module ChurchDiscipline : Discipline
    export define check(ctx : D.List[Lambda.Type], t : Lambda.Term, goal : Lambda.Type) : Bool !{} =
        PureChecking.checks(ctx, t, goal)
    export define proof_of(t : Lambda.Term) : Lambda.Term !{} =
        return t

#! Bare terms as proofs.
export module CurryDiscipline : Discipline
    export define check(ctx : D.List[Lambda.Type], t : Lambda.Term, goal : Lambda.Type) : Bool !{} =
        let unannotated <- plain(t)
        if unannotated then
            Pure.has_type(ctx, t, goal)
        else
            return false
    export define proof_of(t : Lambda.Term) : Lambda.Term !{} =
        erase(t)

#! Intuitionistic logic of implication, conjunction and truth, with Church
#! terms as proofs.
export module Church = Logic(ChurchDiscipline)

#! The same logic with Curry terms as proofs.
export module Curry = Logic(CurryDiscipline)
```

## Erasure and elaboration

Erasure translates a Church proof of $\Gamma \vdash A$ into a Curry proof of the same judgment. Elaboration
translates a Curry proof back, and refuses a term that has no type, or not the goal type, with the reason. Both leave
types and contexts unchanged.

```qvr
#! Erasure, from Church proofs to Curry proofs.
export module Erase
    export family Source : Type = TypeFormula
    export family Target : Type = TypeFormula
    export family SourceContext : Type = D.List[Lambda.Type]
    export family TargetContext : Type = D.List[Lambda.Type]
    export family SourceProof : Type = Lambda.Term
    export family TargetProof : Type = Lambda.Term
    export family Problem : Type = InferenceProblem
    export define formula(a : Lambda.Type) : D.Result[Problem, Lambda.Type] !{} =
        return D.Ok(a)
    export define context(g : D.List[Lambda.Type]) : D.Result[Problem, D.List[Lambda.Type]] !{} =
        return D.Ok(g)
    export define proof(g : D.List[Lambda.Type], p : Lambda.Term, a : Lambda.Type) : D.Result[Problem, Lambda.Term] !{} =
        let t <- erase(p)
        return D.Ok(t)

#! Elaboration, from Curry proofs to Church proofs.
export module Elaborate
    export family Source : Type = TypeFormula
    export family Target : Type = TypeFormula
    export family SourceContext : Type = D.List[Lambda.Type]
    export family TargetContext : Type = D.List[Lambda.Type]
    export family SourceProof : Type = Lambda.Term
    export family TargetProof : Type = Lambda.Term
    export family Problem : Type = InferenceProblem
    export define formula(a : Lambda.Type) : D.Result[Problem, Lambda.Type] !{} =
        return D.Ok(a)
    export define context(g : D.List[Lambda.Type]) : D.Result[Problem, D.List[Lambda.Type]] !{} =
        return D.Ok(g)
    export define proof(g : D.List[Lambda.Type], p : Lambda.Term, a : Lambda.Type) : D.Result[Problem, Lambda.Term] !{} =
        Pure.elaborate(g, p, a)
```

## Tests

The laws of entailment hold for both logics on sample judgments, search agrees with each checker, and what search
proves is satisfied in set models. Peirce's law separates set models from proofs. The remaining tests check what is
refused: a bare term as a Church proof, an untypable term in elaboration and typed normalization, a type variable
read as a placeholder, and a model that does not size a type.

```qvr
module ChurchLaws = L.Laws(Church, Church)
module CurryLaws = L.Laws(Curry, Curry)
module ChurchSearch = L.SearchLaws(Church)
module CurrySearch = L.SearchLaws(Curry)
module ChurchVerdicts = L.VerdictLaws(Church)
module Erasure = T.ProofLaws(Church, Curry, Erase)
module Elaboration = T.ProofLaws(Curry, Church, Elaborate)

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

define samples() : D.List[Lambda.Type] !{} =
    let x <- a()
    let y <- b()
    return D.Cons(x, D.Cons(Arrow(x, y), D.Cons(Arrow(Arrow(x, y), x), D.Cons(Product(x, y), D.Cons(Unit, D.Nil)))))

# Peirce's law ((a → b) → a) → a.
define peirce() : Lambda.Type !{} =
    let x <- a()
    let y <- b()
    return Arrow(Arrow(Arrow(x, y), x), x)

define judgments() : D.List[D.List[Lambda.Type] * Lambda.Type] !{} =
    let x <- a()
    let y <- b()
    let p <- peirce()
    let empty = (D.Nil : D.List[Lambda.Type])
    let modus = (D.Cons(Arrow(x, y), D.Cons(x, D.Nil)), y)
    let constant = (empty, Arrow(y, Arrow(x, y)))
    let swap = (D.Cons(Product(x, y), D.Nil), Product(y, x))
    let curry = (empty, Arrow(Arrow(Product(x, y), x), Arrow(x, Arrow(y, x))))
    let truth = (empty, Unit)
    let missing = (D.Cons(x, D.Nil), y)
    return D.Cons(modus, D.Cons(constant, D.Cons(swap, D.Cons(curry, D.Cons(truth, D.Cons(missing, D.Cons((empty, p), D.Nil)))))))

define models() : D.List[Sizes] !{} =
    let one = Sized(D.Cons(("a", 1), D.Cons(("b", 2), D.Nil)), D.Nil)
    let empty_b = Sized(D.Cons(("a", 2), D.Cons(("b", 0), D.Nil)), D.Nil)
    let empty_a = Sized(D.Cons(("a", 0), D.Cons(("b", 3), D.Nil)), D.Nil)
    return D.Cons(one, D.Cons(empty_b, D.Cons(empty_a, D.Nil)))

define laws_hold() : Bool !{} =
    let xs <- samples()
    let r1 <- ChurchLaws.reflexivity(xs)
    let r2 <- CurryLaws.reflexivity(xs)
    let x <- a()
    let y <- b()
    let base = D.Cons((D.Cons(Arrow(x, y), D.Cons(x, D.Nil)), y), D.Nil)
    let m1 <- ChurchLaws.monotonicity(base, xs)
    let cut = D.Cons((D.Cons(x, D.Nil), x, D.Cons(Arrow(x, y), D.Cons(x, D.Nil)), y), D.Cons((D.Cons(Product(x, y), D.Nil), y, D.Cons(y, D.Nil), Product(y, y)), D.Nil))
    let t1 <- CurryLaws.transitivity(cut)
    let a1 <- L.clean[Lambda.Type](r1)
    let a2 <- L.clean[Lambda.Type](r2)
    let a3 <- L.clean[D.List[Lambda.Type] * Lambda.Type](m1)
    let a4 <- L.clean[D.List[Lambda.Type] * Lambda.Type](t1)
    return a1 && a2 && a3 && a4

define search_agrees() : Bool !{} =
    let js <- judgments()
    let c1 <- ChurchSearch.agreement(js)
    let c2 <- CurrySearch.agreement(js)
    let ok1 <- L.clean[D.List[Lambda.Type] * Lambda.Type](c1)
    let ok2 <- L.clean[D.List[Lambda.Type] * Lambda.Type](c2)
    return ok1 && ok2

define verdicts() : D.List[Bool] !{} =
    let js <- judgments()
    each(js)
where
    define each(rest : D.List[D.List[Lambda.Type] * Lambda.Type]) : D.List[Bool] !{} =
        case rest
            D.Nil =>
                return D.Nil
            D.Cons((g, goal), more) =>
                let v <- Church.entails(g, goal)
                let h <- Church.holds(v)
                let tail <- each(more)
                return D.Cons(h, tail)

define decided() : Bool !{} =
    let vs <- verdicts()
    case vs
        D.Cons(true, D.Cons(true, D.Cons(true, D.Cons(true, D.Cons(true, D.Cons(false, D.Cons(false, D.Nil))))))) =>
            return true
        _ =>
            return false

define verdicts_exclusive() : Bool !{} =
    let js <- judgments()
    let vs <- collect(js)
    let found <- ChurchVerdicts.exclusive(vs)
    L.clean[Search](found)
where
    define collect(rest : D.List[D.List[Lambda.Type] * Lambda.Type]) : D.List[Search] !{} =
        case rest
            D.Nil =>
                return D.Nil
            D.Cons((g, goal), more) =>
                let v <- Church.entails(g, goal)
                let tail <- collect(more)
                return D.Cons(v, tail)

define sound_in_set_models() : Bool !{} =
    let js <- judgments()
    let ms <- models()
    let found <- ChurchSearch.soundness(js, ms)
    L.clean[D.List[Lambda.Type] * Lambda.Type](found)

# Peirce's law is satisfied in every set model and has no proof.
define peirce_separates() : Bool !{} =
    let js <- judgments()
    let ms <- models()
    let found <- ChurchSearch.completeness(js, ms)
    let p <- peirce()
    case found
        L.Fails((D.Nil, goal)) =>
            Lambda.Type.eq(goal, p)
        _ =>
            return false

# A model that does not size b gives no value, and soundness is undecided.
define unsized() : Bool !{} =
    let x <- a()
    let y <- b()
    let m = Sized(D.Cons(("a", 1), D.Nil), D.Nil)
    let s <- Church.satisfies(m, D.Cons(Arrow(x, y), D.Cons(x, D.Nil)), y)
    let v <- Church.value(m, Arrow(x, y))
    let judgment = D.Cons((D.Cons(Arrow(x, y), D.Cons(x, D.Nil)), y), D.Nil)
    let found <- ChurchSearch.soundness(judgment, D.Cons(m, D.Nil))
    case (found, v)
        (L.Undecided(_), D.None) =>
            return s == L.NoValue
        _ =>
            return false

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

define disciplines() : Bool * Bool !{} =
    let s <- s_combinator()
    let t <- s_type()
    let curry <- Curry.check(D.Nil, s, t)
    let church <- Church.check(D.Nil, s, t)
    return (curry, church)

define elaboration_roundtrip() : Bool !{} =
    let s <- s_combinator()
    let t <- s_type()
    let found <- Elaborate.proof(D.Nil, s, t)
    case found
        D.Ok(church) =>
            let ok <- Church.check(D.Nil, church, t)
            let back <- erase(church)
            let same <- Lambda.Term.eq(back, s)
            let curry <- Curry.check(D.Nil, church, t)
            return ok && same && (not curry)
        D.Err(_) =>
            return false

define proof_cases() : D.List[D.List[Lambda.Type] * Lambda.Term * Lambda.Type] !{} =
    let js <- judgments()
    collect(js)
where
    define collect(rest : D.List[D.List[Lambda.Type] * Lambda.Type]) : D.List[D.List[Lambda.Type] * Lambda.Term * Lambda.Type] !{} =
        case rest
            D.Nil =>
                return D.Nil
            D.Cons((g, goal), more) =>
                let tail <- collect(more)
                let v <- Church.entails(g, goal)
                let w <- Church.witness(v)
                case w
                    D.Some(p) =>
                        return D.Cons((g, p, goal), tail)
                    D.None =>
                        return tail

define erasure_preserves() : Bool * Int !{} =
    let cs <- proof_cases()
    let n <- D.length[D.List[Lambda.Type] * Lambda.Term * Lambda.Type](cs)
    let found <- Erasure.preserved(cs)
    let ok <- L.clean[D.List[Lambda.Type] * Lambda.Term * Lambda.Type](found)
    return (ok, n)

define elaboration_preserves() : Bool !{} =
    let s <- s_combinator()
    let t <- s_type()
    let cs <- proof_cases()
    let bare_cases <- erase_all(cs)
    let empty = (D.Nil : D.List[Lambda.Type])
    let found <- Elaboration.preserved(D.Cons((empty, s, t), bare_cases))
    L.clean[D.List[Lambda.Type] * Lambda.Term * Lambda.Type](found)
where
    define erase_all(rest : D.List[D.List[Lambda.Type] * Lambda.Term * Lambda.Type]) : D.List[D.List[Lambda.Type] * Lambda.Term * Lambda.Type] !{} =
        case rest
            D.Nil =>
                return D.Nil
            D.Cons((g, p, goal), more) =>
                let q <- erase(p)
                let tail <- erase_all(more)
                return D.Cons((g, q, goal), tail)

define self_application() : Lambda.Term !{} =
    return Lam(Omitted, App(Lambda.Term.var(0), Lambda.Term.var(0)))

# λx. x x has no simple type: elaboration refuses it, naming the cycle.
define self_application_refused() : Bool !{} =
    let x <- a()
    let t <- self_application()
    let found <- Elaborate.proof(D.Nil, t, Arrow(x, x))
    case found
        D.Err(Cyclic(_, _)) =>
            return true
        _ =>
            return false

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
            let ok <- PureChecking.checks(ctx, t, e)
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
            let ok <- PureChecking.checks(ctx, t, goal)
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

define church_rejections() : Bool !{} =
    let x <- a()
    let y <- b()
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

test "both logics are reflexive, monotone and transitive on samples" =
    expect laws_hold()

test "search agrees with the checker of each logic" =
    expect search_agrees()

test "search decides the sample judgments" =
    expect decided()
    expect verdicts_exclusive()

test "what search proves is satisfied in every set model" =
    expect sound_in_set_models()

test "Peirce's law is satisfied in set models and has no proof" =
    expect peirce_separates()

test "a type the model does not size has no value" =
    expect unsized()

test "Curry checks the bare S combinator and Church refuses it" =
    expect disciplines() == (true, false)

test "elaboration gives a Church term whose erasure is the input" =
    expect elaboration_roundtrip()

test "erasure carries Church proofs to Curry proofs" =
    expect erasure_preserves() == (true, 5)

test "elaboration carries Curry proofs to Church proofs" =
    expect elaboration_preserves()

test "self-application is refused by elaboration" =
    expect self_application_refused()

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

test "the Church checker says why a term has no type" =
    expect church_rejections()
```
