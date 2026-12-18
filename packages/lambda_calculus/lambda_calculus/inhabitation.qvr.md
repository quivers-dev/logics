---
title: "Inhabitation by uniform proof search"
description: "A decision procedure for whether a type is inhabited in a context, which returns a Church term of the type when there is one."
---

Read as a logic, $\Gamma \vdash A$ holds when some term has type $A$ in $\Gamma$. `inhabit` searches for a Church term
by *uniform proofs* ([Miller, Nadathur, Pfenning and Scedrov, 1991](https://doi.org/10.1016/0168-0072(91)90068-W)): a
goal $A \to B$ is proved by a binder, $A \times B$ by a pair and $\mathbf{1}$ by $\star$, and an atomic goal by a
hypothesis followed by a *spine* of eliminations (applications to proved arguments, and projections) that ends in the
goal. Uniform proofs are complete for the intuitionistic logic of $\to$, $\times$ and $\mathbf{1}$.

A branch of the search that meets a goal it is already pursuing in a context with the same set of types is
abandoned. This loses no proof: the shortest proof never repeats a judgment along a branch, since the proof of the lower occurrence could replace that of the upper one. Every type in a context or goal on a branch is a subformula of the judgment searched, so
there are finitely many such judgments; each call adds a new one to the branch, and the number not yet on it
decreases. The search thus terminates, and decides inhabitation.

The search is a recursion over goals and the spines of hypotheses, and it returns the term it finds. A QVR deduction
over judgments $\Gamma \vdash A$ would derive the same items, but its items are the judgments reachable from one
runtime goal, and recovering a Church term from a derivation needs the proof witnesses of premise-free rules, which
Quivers 0.91.0 does not give (draft pull request #552). The search stays a recursion until both are available.
`member_type`, `subset` and `repeated` are the standard library's `any` and `all`.

```qvr
import std.data as D
import lambda_calculus.syntax as S
open S

#! The outcome of proof search: a Church term, or none.
export family Search : Type
    constructor Found : Lambda.Term -> Search
    constructor Empty : Search

family Elimination : Type
    constructor ApplyTo : Lambda.Type -> Elimination
    constructor First : Elimination
    constructor Second : Elimination

define prefix_all(e : Elimination, spines : D.List[D.List[Elimination]]) : D.List[D.List[Elimination]] !{} =
    D.List.map[D.List[Elimination], D.List[Elimination]](s -> D.Cons(e, s), spines)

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
    D.any[Lambda.Type](same, xs)
where
    define same(x : Lambda.Type) : Bool !{} =
        Lambda.Type.eq(t, x)

define subset(xs : D.List[Lambda.Type], ys : D.List[Lambda.Type]) : Bool !{} =
    D.all[Lambda.Type](inside, xs)
where
    define inside(x : Lambda.Type) : Bool !{} =
        member_type(x, ys)

define repeated(ctx : D.List[Lambda.Type], goal : Lambda.Type, seen : D.List[D.List[Lambda.Type] * Lambda.Type]) : Bool !{} =
    D.any[D.List[Lambda.Type] * Lambda.Type](again, seen)
where
    define again(judgment : D.List[Lambda.Type] * Lambda.Type) : Bool !{} =
        let (c, g) = judgment
        let same_goal <- Lambda.Type.eq(goal, g)
        let one <- subset(ctx, c)
        let two <- subset(c, ctx)
        return same_goal && one && two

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

## Tests

Search proves $a \to a$ and $(a \times b) \to (b \times a)$, with terms the Church checker accepts, and finds nothing
for $a \to b$ or for Peirce's law $((a \to b) \to a) \to a$. The search for Peirce's law meets its own goal again on a
branch, which the loop check abandons.

```qvr
define church_types(ctx : D.List[Lambda.Type], goal : Lambda.Type) : Bool !{} =
    let found <- inhabit(ctx, goal, D.Nil)
    case found
        Found(t) =>
            annotated(t)
        Empty =>
            return false

define searches() : Bool !{} =
    let a = Base("a")
    let b = Base("b")
    let identity <- church_types(D.Nil, Arrow(a, a))
    let swap <- church_types(D.Nil, Arrow(Product(a, b), Product(b, a)))
    let none <- inhabit(D.Nil, Arrow(a, b), D.Nil)
    let peirce <- inhabit(D.Nil, Arrow(Arrow(Arrow(a, b), a), a), D.Nil)
    case (none, peirce)
        (Empty, Empty) =>
            return identity && swap
        _ =>
            return false

test "search decides inhabitation" =
    expect searches()
```
