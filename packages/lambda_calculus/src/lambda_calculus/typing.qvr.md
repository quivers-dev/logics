---
title: "Type inference, elaboration, and typed normalization"
description: "Inference of the types of terms with omitted annotations over a signature of constants, principal types, elaboration into Church terms, and normalization of typable terms."
---

A term whose binders carry no types may still have a type, and it then stands for a Church term with the annotations restored. This module states type inference for terms with omitted annotations as a typing judgment, names the types that a term leaves undetermined, and normalizes typable terms with [`lambda_calculus.reduction`](reduction.qvr.md). The type formers are the arrow, the product, and the unit type of [`lambda_calculus.syntax`](syntax.qvr.md).

## Inference

Inference is the judgment `HasType`. Its rules are those that [`lambda_calculus.checking`](checking.qvr.md) states for Church terms, together with the rule `bare` for a binder whose annotation is omitted. Nothing in a bare binder gives its type, and so the search for a derivation leaves that type unknown and solves for it by unification with an occurs check ([Robinson, 1965](https://doi.org/10.1145/321250.321253)). A type variable of the syntax is a constant of the judgment, so it unifies only with itself or with an unknown.

The arguments of a judgment are terms of a syntax, and so the other data of inference are terms as well. The syntax `Typed` extends `Lambda` with four sorts. `Declarations` lists the declared constants with their types, `Binders` lists the types of omitted binders, a `Goal` is `Principal` or `At(A)`, and an `Elaboration` is the result `Elaborated(A, Q)` of a type $A$ and a list $Q$ of binder types. The private judgment `Declares` reads the type of a constant from the declarations, and it has no rule for a constant that they do not list.

`HasType(sig, ctx, t, seen, ty, all)` takes the declarations, the context, the term `t`, and the list `seen` of the types of the omitted binders met before `t`, the latest first. It returns the type of `t` and the list `all`, which adds the binders of `t` to `seen`. The rule `bare` puts the type of its binder at the head of the list before it types the body, and the rules for applications and pairs pass the list from the left part to the right. The list thus holds the types of the omitted binders in the reverse of preorder, in which a binder comes before its body and a function before its argument.

Each elimination rule infers the type of the term that it eliminates and then meets that type with the form that the rule requires. The rule `application` infers a type $C$ for the function, meets $C$ with an arrow $A \to B$ through the premise `Meets`, whose one rule equates its two arguments, and only then types the argument at $A$. The rules `first` and `second` likewise infer a type for the body of a projection and meet it with a product. A term with no type is thus refused for its own reason before its type is compared with any other, and a function with no arrow type is refused before its argument is typed.

`Elaborates(sig, ctx, t, goal, result)` is the exported judgment. Its rule `principal` returns the inferred type with the binder types, and its rule `at` infers a type and then meets it with the type $A$ of the goal `At(A)`. In both rules the list of binder types starts empty.

A derivation may leave a type undetermined, as it does for the binder of $\lambda y.\, y$ in $(\lambda f.\, x)\, (\lambda y.\, y)$. The generated `Elaborates.infer` then fails with `Undetermined` and the result as a value of `Elaborates.Open`, in which each undetermined type is an unknown. `named_outcome` in the next section replaces each unknown with a type variable that is not in use.

`Problem` is the reason that a term has no type, or not the type asked for. `problem_of` reads it from a failure of `Elaborates` as the innermost reason, that is, the reason that remains once the rules and premises under which the failure arose are set aside. The constructors of `Problem` are the following.

- `FreeVariable(i)` reports the index $i$ of a variable outside the context.
- `UnknownConstant(c)` reports a constant $c$ that the declarations do not list, for which `Declares` has no rule.
- `Clash(l, r)` reports two types that do not unify. Both are values of `Elaborates.Open`, and so either may contain unknowns.
- `Cyclic(u, t)` reports an unknown `u` that unification would have to equate with a type `t` in which it occurs.
- `OtherFailure(f)` keeps any other failure as the value `f` of `Elaborates.Failure`: `NoRule` for a query of another form to which no rule applies, `Exhausted` for a search that uses up its budget, `OutsideFragment` for a pair of terms that unification does not treat, and `Undetermined` for a result whose unknowns cannot be named.

The block below declares the syntax `Typed`, the four judgments, and `Problem`, and it defines `problem_of`.

```qvr
import std.data as D
import lambda_calculus.syntax as S
import lambda_calculus.reduction as Reduction
import lambda_calculus.checking as Check
open S
open Reduction

#! The syntax with lists of declared constants and of binder types, and the outcome of inference.
export syntax Typed extends S.Lambda
    sorts
        Declarations : object
        Binders : object
        Goal : object
        Elaboration : object
    constructors
        NoDeclarations : Declarations
        Declare : Name, Type, Declarations -> Declarations
        NoBinders : Binders
        Binder : Type, Binders -> Binders
        Principal : Goal
        At : Type -> Goal
        Elaborated : Type, Binders -> Elaboration

deriving (Fold) for Typed.Binders

judgment Declares(sig : Declarations in, c : Name in, ty : Type out)
    rule here : |- Declares(Declare(c, A, G), c, A)
    rule later : Declares(G, c, A) |- Declares(Declare(d, B, G), c, A)

# An inferred type meets the form that an elimination or a goal requires. The premise follows inference, so a term with no type is refused for its own reason.
judgment Meets(inferred : Type in, wanted : Type out)
    rule same : |- Meets(A, A)

# `seen` lists the types of the omitted binders met before `t`, the latest first, and `all` adds those of `t`.
judgment HasType(sig : Declarations in, ctx : Context[Type] in, t : Term in, seen : Binders in, ty : Type out, all : Binders out)
    rule variable : lookup(ctx, i, A) |- HasType(G, ctx, Term.var(i), R, A, R)
    rule constant : Declares(G, c, A) |- HasType(G, ctx, Const(c), R, A, R)
    rule annotated : HasType(G, (ctx, x : A), M[x], R, B, Q) |- HasType(G, ctx, Lam(Given(A), x. M[x]), R, Arrow(A, B), Q)
    rule bare : HasType(G, (ctx, x : A), M[x], Binder(A, R), B, Q) |- HasType(G, ctx, Lam(Omitted, x. M[x]), R, Arrow(A, B), Q)
    rule application : HasType(G, ctx, F, R, C, P), Meets(C, Arrow(A, B)), HasType(G, ctx, N, P, A, Q) |- HasType(G, ctx, App(F, N), R, B, Q)
    rule pairing : HasType(G, ctx, M, R, A, P), HasType(G, ctx, N, P, B, Q) |- HasType(G, ctx, Pair(M, N), R, Product(A, B), Q)
    rule first : HasType(G, ctx, M, R, C, Q), Meets(C, Product(A, B)) |- HasType(G, ctx, Fst(M), R, A, Q)
    rule second : HasType(G, ctx, M, R, C, Q), Meets(C, Product(A, B)) |- HasType(G, ctx, Snd(M), R, B, Q)
    rule unit : |- HasType(G, ctx, Star, R, Unit, R)

#! The type of a term and the types of its omitted binders, the latest first, at a given type or at its principal type.
export judgment Elaborates(sig : Declarations in, ctx : Context[Type] in, t : Term in, goal : Goal in, result : Elaboration out)
    rule at : HasType(G, ctx, M, NoBinders, B, Q), Meets(B, A) |- Elaborates(G, ctx, M, At(A), Elaborated(A, Q))
    rule principal : HasType(G, ctx, M, NoBinders, A, Q) |- Elaborates(G, ctx, M, Principal, Elaborated(A, Q))

#! Why a term has no type, or not the type asked for. `OtherFailure` keeps a failure that is none of the others.
export family Problem : Type
    constructor FreeVariable : Int -> Problem
    constructor UnknownConstant : String -> Problem
    constructor Clash : Elaborates.Open, Elaborates.Open -> Problem
    constructor Cyclic : Elaborates.Open, Elaborates.Open -> Problem
    constructor OtherFailure : Elaborates.Failure -> Problem

deriving (Fold) for Elaborates.Failure

# The innermost reason of a failure.
define problem_of(failure : Elaborates.Failure) : Problem !{} =
    Elaborates.Failure.fold[Problem](within, concluding, unbound, clash, cyclic, no_rule, exhausted, outside, undetermined, failure)
where
    define within(rule_met : Elaborates.Rule, position : Int, reason : Problem) : Problem !{} =
        return reason
    define concluding(rule_met : Elaborates.Rule, reason : Problem) : Problem !{} =
        return reason
    define unbound(i : Int, size : Int) : Problem !{} =
        return FreeVariable(i)
    define clash(left : Elaborates.Open, right : Elaborates.Open) : Problem !{} =
        return Clash(left, right)
    define cyclic(unknown : Elaborates.Open, inside : Elaborates.Open, left : Elaborates.Open, right : Elaborates.Open) : Problem !{} =
        return Cyclic(unknown, inside)
    define no_rule(asked : Elaborates.Judgment, inputs : Elaborates.Inputs) : Problem !{} =
        case (asked, inputs)
            (Elaborates.Judgment.Declares, Elaborates.Inputs.Cons(_, Elaborates.Inputs.Cons(Elaborates.Open.Name.value(c), Elaborates.Inputs.Nil))) =>
                return UnknownConstant(c)
            _ =>
                return OtherFailure(Elaborates.Failure.NoRule(asked, inputs))
    define exhausted(asked : Elaborates.Judgment, budget : Int) : Problem !{} =
        return OtherFailure(Elaborates.Failure.Exhausted(asked, budget))
    define outside(left : Elaborates.Open, right : Elaborates.Open) : Problem !{} =
        return OtherFailure(Elaborates.Failure.OutsideFragment(left, right))
    define undetermined(result : Elaborates.Open) : Problem !{} =
        return OtherFailure(Elaborates.Failure.Undetermined(result))
```

## Typing with constants

`Typing(Sig)` gathers inference, checking against a goal, elaboration, and normalization for terms over the constants of a `Constants` module `Sig`, and `Pure` is `Typing(NoConstants)`. Contexts list types innermost first. The declarations that `Typing(Sig)` gives the judgment are the constants of the term that `Sig` lists, each declared once with its type.

`principal`, `elaborate`, and `normalize` return a `Problem` for a term that they refuse, and `has_type` returns false for it. The problem is `FreeVariable(i)` for an index outside the context, `UnknownConstant(c)` for a constant that `Sig` does not list, and otherwise the `Clash` or `Cyclic` that the judgment meets first. Since the rules type the function of an application before its argument, an application whose function has no arrow type is refused with `Clash` whatever its argument is.

A term *has type* $A$ in a context when its inferred type unifies with $A$, with the type variables of $A$ and of the context rigid. `has_type` decides this for terms whose annotations are given, omitted, or mixed. `principal` returns the inferred type itself, with each undetermined type named apart from the type variables of the context, of the term's annotations, and of the types of the constants that the term uses.

The names are the first of `t0`, `t1`, and so on that are not in use. The unknowns receive them in the order in which they first occur in the type and then in the types of the omitted binders in preorder.

`elaborate` returns a Church term of the goal type whose erasure is the erasure of the input, or the `Problem` when the input does not have the goal type. It gives each omitted binder, in preorder, the type that the judgment found for it, and it names undetermined binder types apart from the type variables of the context, the goal, the term's annotations, and the types of the constants that the term uses.

`normalize` takes no goal. It returns the normal form of a term that has some type in the context, and the `Problem` for a term that has none.

That the inferred type is principal, in that every type of the term is an instance of it, is the standard property of inference by unification, and the package does not prove it. The tests below compare `principal` with the known principal type of the S combinator and check that generated terms have the type it returns. They do not check that every other type of a term is an instance.

The block below defines the private operations that name unknowns and annotate binders, followed by `Typing` and `Pure`.

```qvr
define type_names(t : Lambda.Type) : D.List[String] !{} =
    Lambda.Type.fold[D.List[String]](none, one, both, both, nothing, t)
where
    define none(name : String) : D.List[String] !{} =
        return D.Nil
    define one(name : String) : D.List[String] !{} =
        return D.Cons(name, D.Nil)
    define both(x : D.List[String], y : D.List[String]) : D.List[String] !{} =
        D.append[String](x, y)
    define nothing() : D.List[String] !{} =
        return D.Nil

# The types that the annotations of `t` give.
define annotations(t : Lambda.Term) : D.List[Lambda.Type] !{} =
    Lambda.Term.fold[D.List[Lambda.Type]](constant, abstraction, both, both, same, same, nothing, variable, t)
where
    define constant(name : String) : D.List[Lambda.Type] !{} =
        return D.Nil
    define nothing() : D.List[Lambda.Type] !{} =
        return D.Nil
    define variable(i : Int) : D.List[Lambda.Type] !{} =
        return D.Nil
    define same(x : D.List[Lambda.Type]) : D.List[Lambda.Type] !{} =
        return x
    define both(x : D.List[Lambda.Type], y : D.List[Lambda.Type]) : D.List[Lambda.Type] !{} =
        D.append[Lambda.Type](x, y)
    define abstraction(a : Lambda.Annotation, body : D.List[Lambda.Type]) : D.List[Lambda.Type] !{} =
        case a
            Given(ty) =>
                return D.Cons(ty, body)
            Omitted =>
                return body

define constants_of(t : Lambda.Term) : D.List[String] !{} =
    Lambda.Term.fold[D.List[String]](named, abstraction, both, both, one, one, none, variable, t)
where
    define named(name : String) : D.List[String] !{} =
        return D.Cons(name, D.Nil)
    define none() : D.List[String] !{} =
        return D.Nil
    define variable(i : Int) : D.List[String] !{} =
        return D.Nil
    define abstraction(a : Lambda.Annotation, body : D.List[String]) : D.List[String] !{} =
        return body
    define one(x : D.List[String]) : D.List[String] !{} =
        return x
    define both(x : D.List[String], y : D.List[String]) : D.List[String] !{} =
        D.append[String](x, y)

# The first `n` of the names t0, t1, ... that are not in use.
define fresh_names(used : D.List[String], n : Int) : D.List[String] !{} =
    let taken <- D.length[String](used)
    let numbers <- D.range(0, n + taken)
    let labels <- D.List.map[Int, String](label, numbers)
    let unused <- D.filter[String](free, labels)
    D.take[String](n, unused)
where
    define label(i : Int) : String !{} =
        let digits <- D.show_int(i)
        return "t" + digits
    define free(name : String) : Bool !{} =
        let found <- D.member[String](D.eq_string, name, used)
        return not found

# The unknowns of an undetermined outcome: those of the type, then those of the binders in preorder.
define unknowns(t : Elaborates.Open) : D.List[Int] !{} =
    case t
        Elaborates.Unknown(n) =>
            return D.Cons(n, D.Nil)
        Elaborates.Open.Arrow(a, b) =>
            both(a, b)
        Elaborates.Open.Product(a, b) =>
            both(a, b)
        Elaborates.Open.Elaborated(a, binders) =>
            both(a, binders)
        Elaborates.Open.Binder(a, earlier) =>
            both(earlier, a)
        _ =>
            return D.Nil
where
    define both(x : Elaborates.Open, y : Elaborates.Open) : D.List[Int] !{} =
        let left <- unknowns(x)
        let right <- unknowns(y)
        D.append[Int](left, right)

# The list without the later copies of an element.
define distinct[A : Type](eq_A : A * A -> Bool !{}, xs : D.List[A]) : D.List[A] !{} =
    D.fold_left[A, D.List[A]](add, D.Nil, xs)
where
    define add(seen : D.List[A], x : A) : D.List[A] !{} =
        let found <- D.member[A](eq_A, x, seen)
        if found then
            return seen
        else
            D.append[A](seen, D.Cons(x, D.Nil))

# An open type with a type variable for each unknown, or `None` for a term that is no type.
define named_type(names : D.List[Int * String], t : Elaborates.Open) : D.Option[Lambda.Type] !{} =
    case t
        Elaborates.Unknown(n) =>
            let found <- D.lookup[Int, String](D.eq_int, n, names)
            case found
                D.Some(name) =>
                    return D.Some(Var(name))
                D.None =>
                    return D.None
        Elaborates.Open.Base(Elaborates.Open.Name.value(name)) =>
            return D.Some(Base(name))
        Elaborates.Open.Var(Elaborates.Open.Name.value(name)) =>
            return D.Some(Var(name))
        Elaborates.Open.Unit =>
            return D.Some(Unit)
        Elaborates.Open.Arrow(a, b) =>
            let x <- named_type(names, a)
            let y <- named_type(names, b)
            case (x, y)
                (D.Some(left), D.Some(right)) =>
                    return D.Some(Arrow(left, right))
                _ =>
                    return D.None
        Elaborates.Open.Product(a, b) =>
            let x <- named_type(names, a)
            let y <- named_type(names, b)
            case (x, y)
                (D.Some(left), D.Some(right)) =>
                    return D.Some(Product(left, right))
                _ =>
                    return D.None
        _ =>
            return D.None

define named_binders(names : D.List[Int * String], t : Elaborates.Open) : D.Option[Typed.Binders] !{} =
    case t
        Elaborates.Open.NoBinders =>
            return D.Some(NoBinders)
        Elaborates.Open.Binder(a, earlier) =>
            let x <- named_type(names, a)
            let y <- named_binders(names, earlier)
            case (x, y)
                (D.Some(ty), D.Some(rest)) =>
                    return D.Some(Binder(ty, rest))
                _ =>
                    return D.None
        _ =>
            return D.None

# An undetermined outcome with each unknown replaced by a type variable that is not in use.
define named_outcome(used : D.List[String], t : Elaborates.Open) : D.Option[Typed.Elaboration] !{} =
    let met <- unknowns(t)
    let each <- distinct[Int](D.eq_int, met)
    let n <- D.length[Int](each)
    let fresh <- fresh_names(used, n)
    let names <- D.zip[Int, String](each, fresh)
    case t
        Elaborates.Open.Elaborated(a, binders) =>
            let x <- named_type(names, a)
            let y <- named_binders(names, binders)
            case (x, y)
                (D.Some(ty), D.Some(types)) =>
                    return D.Some(Elaborated(ty, types))
                _ =>
                    return D.None
        _ =>
            return D.None

family Annotating : Type = D.List[Lambda.Type] -> Lambda.Term * D.List[Lambda.Type] !{}

# Give each omitted binder of `t`, in preorder, the next type of the list.
define annotate(t : Lambda.Term, types : D.List[Lambda.Type]) : Lambda.Term !{} =
    let run <- Lambda.Term.fold[Annotating](constant, abstraction, application, pair, first, second, star, variable, t)
    let (filled, _) <- run(types)
    return filled
where
    define still(u : Lambda.Term) : Annotating !{} =
        return at
    where
        define at(left : D.List[Lambda.Type]) : Lambda.Term * D.List[Lambda.Type] !{} =
            return (u, left)
    define constant(name : String) : Annotating !{} =
        still(Const(name))
    define variable(i : Int) : Annotating !{} =
        still(Lambda.Term.var(i))
    define star() : Annotating !{} =
        still(Star)
    define abstraction(a : Lambda.Annotation, body : Annotating) : Annotating !{} =
        return at
    where
        define at(left : D.List[Lambda.Type]) : Lambda.Term * D.List[Lambda.Type] !{} =
            case (a, left)
                (Omitted, D.Cons(ty, rest)) =>
                    let (inner, after) <- body(rest)
                    return (Lam(Given(ty), inner), after)
                _ =>
                    let (inner, after) <- body(left)
                    return (Lam(a, inner), after)
    define application(f : Annotating, x : Annotating) : Annotating !{} =
        return at
    where
        define at(left : D.List[Lambda.Type]) : Lambda.Term * D.List[Lambda.Type] !{} =
            let (function, after) <- f(left)
            let (argument, rest) <- x(after)
            return (App(function, argument), rest)
    define pair(p : Annotating, q : Annotating) : Annotating !{} =
        return at
    where
        define at(left : D.List[Lambda.Type]) : Lambda.Term * D.List[Lambda.Type] !{} =
            let (one, after) <- p(left)
            let (two, rest) <- q(after)
            return (Pair(one, two), rest)
    define first(p : Annotating) : Annotating !{} =
        return at
    where
        define at(left : D.List[Lambda.Type]) : Lambda.Term * D.List[Lambda.Type] !{} =
            let (inner, rest) <- p(left)
            return (Fst(inner), rest)
    define second(p : Annotating) : Annotating !{} =
        return at
    where
        define at(left : D.List[Lambda.Type]) : Lambda.Term * D.List[Lambda.Type] !{} =
            let (inner, rest) <- p(left)
            return (Snd(inner), rest)

define preorder(binders : Typed.Binders) : D.List[Lambda.Type] !{} =
    let latest_first <- Typed.Binders.fold[D.List[Lambda.Type]](none, more, binders)
    D.reverse[Lambda.Type](latest_first)
where
    define none() : D.List[Lambda.Type] !{} =
        return D.Nil
    define more(a : Lambda.Type, rest : D.List[Lambda.Type]) : D.List[Lambda.Type] !{} =
        return D.Cons(a, rest)

export module Typing(Sig : Constants)
    # The constants of `t` that `Sig` lists, with their types. They are a set of names, so each is listed once.
    define listed(t : Lambda.Term) : D.List[String * Lambda.Type] !{} =
        let occurrences <- constants_of(t)
        let names <- distinct[String](D.eq_string, occurrences)
        D.List.fold[String, D.List[String * Lambda.Type]](none, more, names)
    where
        define none() : D.List[String * Lambda.Type] !{} =
            return D.Nil
        define more(name : String, rest : D.List[String * Lambda.Type]) : D.List[String * Lambda.Type] !{} =
            let found <- Sig.constant_type(name)
            case found
                D.Some(ty) =>
                    return D.Cons((name, ty), rest)
                D.None =>
                    return rest

    # The outcome of `Elaborates`, with each type that it leaves undetermined named apart from the types it is given.
    define solve(ctx : D.List[Lambda.Type], t : Lambda.Term, goal : Typed.Goal, wanted : D.List[Lambda.Type]) : D.Result[Problem, Typed.Elaboration] !{} =
        let entries <- listed(t)
        let sig <- D.List.fold[String * Lambda.Type, Typed.Declarations](none, declare, entries)
        let of_constants <- D.List.map[String * Lambda.Type, Lambda.Type](type_of_entry, entries)
        let of_term <- annotations(t)
        let given <- D.concat[Lambda.Type](D.Cons(ctx, D.Cons(wanted, D.Cons(of_term, D.Cons(of_constants, D.Nil)))))
        let mentioned <- D.List.map[Lambda.Type, D.List[String]](type_names, given)
        let used <- D.concat[String](mentioned)
        let outermost_first <- D.reverse[Lambda.Type](ctx)
        let found <- Elaborates.infer(sig, outermost_first, t, goal)
        case found
            Ok(result) =>
                return D.Ok(result)
            Err(Elaborates.Failure.Undetermined(open_result)) =>
                let named <- named_outcome(used, open_result)
                D.option_to_result[Problem, Typed.Elaboration](OtherFailure(Elaborates.Failure.Undetermined(open_result)), named)
            Err(failure) =>
                let problem <- problem_of(failure)
                return D.Err(problem)
    where
        define none() : Typed.Declarations !{} =
            return NoDeclarations
        define declare(entry : String * Lambda.Type, rest : Typed.Declarations) : Typed.Declarations !{} =
            let (name, ty) = entry
            return Declare(name, ty, rest)
        define type_of_entry(entry : String * Lambda.Type) : Lambda.Type !{} =
            let (_, ty) = entry
            return ty

    #! The principal type of `t`, with each undetermined type named apart from
    #! the type variables of the context, of the term's annotations and of the
    #! types of the constants the term uses.
    export define principal(ctx : D.List[Lambda.Type], t : Lambda.Term) : D.Result[Problem, Lambda.Type] !{} =
        let found <- solve(ctx, t, Principal, D.Nil)
        case found
            D.Ok(Elaborated(ty, _)) =>
                return D.Ok(ty)
            D.Err(p) =>
                return D.Err(p)

    #! Whether `t` has the goal type in the context.
    export define has_type(ctx : D.List[Lambda.Type], t : Lambda.Term, goal : Lambda.Type) : Bool !{} =
        let found <- solve(ctx, t, At(goal), D.Cons(goal, D.Nil))
        D.is_ok[Problem, Typed.Elaboration](found)

    #! A Church term of the goal type whose erasure is the erasure of `t`.
    #! Undetermined binder types become type variables named apart from those
    #! of the context, the goal, the term's annotations and the types of the
    #! constants the term uses.
    export define elaborate(ctx : D.List[Lambda.Type], t : Lambda.Term, goal : Lambda.Type) : D.Result[Problem, Lambda.Term] !{} =
        let found <- solve(ctx, t, At(goal), D.Cons(goal, D.Nil))
        case found
            D.Ok(Elaborated(_, binders)) =>
                let types <- preorder(binders)
                let filled <- annotate(t, types)
                return D.Ok(filled)
            D.Err(p) =>
                return D.Err(p)

    #! The normal form of a typable term; a term with no type is refused.
    export define normalize(ctx : D.List[Lambda.Type], t : Lambda.Term) : D.Result[Problem, Lambda.Term] !{} =
        let found <- principal(ctx, t)
        case found
            D.Ok(_) =>
                let n <- normal_form(t)
                return D.Ok(n)
            D.Err(p) =>
                return D.Err(p)

#! Typing without constants.
export module Pure = Typing(NoConstants)
```

## Tests

The unit tests check single terms, and we group them by subject. For normalization, $\Omega$ is `Unfinished` under a bound of 50 steps and `normalize` refuses it with `Cyclic`. With a constant $d : e$ listed, the term $(\lambda x.\, d)\, \Omega$ reaches $d$ under `reduce`, and `normalize` refuses it too with `Cyclic`, though it has a normal form, since $\Omega$ has no type. For $\pi_1 \langle K\, y\, x, \star \rangle$ in a context that types $x$ and $y$, both normalizers return $y$, and `reduce` with a bound of one step is `Unfinished`.

For rigidity, the bare identity has the type $(u_0 \to u_0) \to (u_0 \to u_0)$ and does not have the type $u_0 \to u_1$. A type variable of the goal thus neither collides with an unknown of inference nor unifies with a different type variable.

For naming, elaborating $(\lambda f.\, x)\, (\lambda y.\, y)$ at $e$, with $x : e$ in the context, gives the undetermined type of $y$ the name `t0`, and the name `t2` when `t0` and `t1` occur in the context and the goal. With a constant $c : t_0$, the principal type of $\lambda x.\, \langle x, c \rangle$ is $t_1 \to t_1 \times t_0$ and that of $\pi_1 \langle \lambda x.\, x, c \rangle$ is $t_1 \to t_1$, and elaborating $\pi_1 \langle (\lambda f.\, d)\, (\lambda y.\, y), c \rangle$ at $e$, with $d : e$, gives the type of $y$ the name `t1`. The principal type of the S combinator is $(t_0 \to t_1 \to t_2) \to (t_0 \to t_1) \to t_0 \to t_2$. A further test checks the private `fresh_names` on two lists of names in use: the first name apart from `t2`, `t0`, and `t1` is `t3`, and the first apart from `t9` is `t0`.

For the declarations, one test types a term in which a constant occurs many times. It pairs a tree of pairs whose eight leaves are the constant $c$ with $\pi_1 \star$, which has no type, and it expects `principal` to refuse the pair with `Clash` within a budget of 5000 evaluation steps. Since $c$ is declared once, each leaf has one derivation, and so the refusal of the projection ends the search.

For the order of failures, the application of $\star$ to an unlisted constant is refused with `Clash`, since $\star$ has no arrow type, and the application of $\lambda x.\, \star$ to the same constant is refused with `UnknownConstant`. The first projection of the self-application $\lambda x.\, x\, x$ is refused with `Cyclic`, which is the reason that its body has no type, and the first projection of the identity is refused with `Clash`, since its body has a type that is no product.

The two properties run on 300 generated terms each, in the empty context and without constants. A generated term that has no type there, which includes every term with a free variable or a constant, passes without further check, so the properties bear on the typable terms among those generated. The first checks that such a term elaborates at its principal type into a term that the Church checker accepts at that type and whose erasure is the erasure of the input. The second checks that `normalize` returns a term that has no further step and has the principal type of the input.

One test enumerates the closed bare terms without constants of one to five constructors, built from variables, abstractions, applications, pairs, projections, and the unit element, and applies the same two checks to every one that has a type. It also pins the number of terms of each size and the number of them that have a type: 1 of 1, 2 of 4, 6 of 17, 25 of 82, and 111 of 435.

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
            let ok <- Check.PureChecking.checks(ctx, t, e)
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
            let ok <- Check.PureChecking.checks(ctx, t, goal)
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
                    let ok <- Check.PureChecking.checks(D.Nil, u, ty)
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

test "a type variable of the goal does not collide with an unknown" =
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

define first_name(used : D.List[String]) : D.Option[String] !{} =
    let names <- fresh_names(used, 1)
    D.head[String](names)

test "a fresh name skips the names in use" =
    expect first_name(D.Cons("t2", D.Cons("t0", D.Cons("t1", D.Nil)))) == D.Some("t3")
    expect first_name(D.Cons("t9", D.Nil)) == D.Some("t0")

# A tree of pairs with the constant c at each of its 2 ^ depth leaves.
define leaves(depth : Int) : Lambda.Term !{} =
    if depth <= 0 then
        return Const("c")
    else
        let half <- leaves(depth - 1)
        return Pair(half, half)

# ⟨t, π1 ⋆⟩, for a tree t with eight leaves. Each leaf has one derivation, so the refusal of the projection ends the search.
define refused_after_leaves() : Bool !{} =
    let tree <- leaves(3)
    let found <- GenericTyping.principal(D.Nil, Pair(tree, Fst(Star)))
    case found
        D.Err(Clash(_, _)) =>
            return true
        _ =>
            return false

test "a constant in many positions is listed once" [fuel=5000] =
    expect refused_after_leaves()

# The function of an application is asked for an arrow before the argument is typed.
define function_first() : Bool !{} =
    let found <- Pure.principal(D.Nil, App(Star, Const("zz")))
    let listed_function <- Pure.principal(D.Nil, App(Lam(Omitted, Star), Const("zz")))
    case (found, listed_function)
        (D.Err(Clash(_, _)), D.Err(UnknownConstant("zz"))) =>
            return true
        _ =>
            return false

test "an application reports its function before its argument" =
    expect function_first()

# The body of a projection is typed before it is asked for a product.
define projected() : Bool !{} =
    let w <- self_application()
    let untypable <- Pure.principal(D.Nil, Fst(w))
    let no_product <- Pure.principal(D.Nil, Fst(Lam(Omitted, Lambda.Term.var(0))))
    case (untypable, no_product)
        (D.Err(Cyclic(_, _)), D.Err(Clash(_, _))) =>
            return true
        _ =>
            return false

test "a projection reports a body with no type for its own reason and a typed body that is no product as a clash" =
    expect projected()
```

## References

- Robinson, J. A. (1965). A machine-oriented logic based on the resolution principle. *Journal of the ACM*, 12(1), 23–41. [doi:10.1145/321250.321253](https://doi.org/10.1145/321250.321253)
