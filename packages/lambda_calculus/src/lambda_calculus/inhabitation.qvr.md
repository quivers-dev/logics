---
title: "Inhabitation by uniform proof search"
description: "A decision procedure for whether a type is inhabited in a context, which returns a Church term of the type when there is one."
---

The inhabitation problem asks for a term of type $A$ in a context $\Gamma$, if there is one. Read as a logic, $\Gamma \vdash A$ holds when some term has type $A$ in $\Gamma$. `inhabit` searches for a Church term by *uniform proofs* in the sense of [Miller, Nadathur, Pfenning and Scedrov (1991)](https://doi.org/10.1016/0168-0072(91)90068-W). A goal $A \to B$ is proved by a binder, $A \times B$ by a pair and $\mathbf{1}$ by $\star$. An atomic goal, which is a base type or a type variable, is proved by a hypothesis followed by a *spine* of eliminations (applications to proved arguments, and projections) that ends in the goal. Uniform proofs are complete for the intuitionistic logic of $\to$, $\times$ and $\mathbf{1}$.

A branch of the search that meets a goal it is already pursuing, in a context with the same set of types, is abandoned. This loses no proof, since a shortest proof never repeats a judgment along a branch: the proof of the lower occurrence could replace that of the upper one. Every type in a context or goal on a branch is a subformula of the judgment searched, so there are finitely many such judgments. Each call adds one of them to the branch, and so the number not yet on it decreases. The search thus terminates, and it decides inhabitation.

`inhabit(ctx, goal, seen)` takes a context, innermost first, a goal, and the judgments already on the branch, for which a caller passes the empty list. It returns `Found(t)`, where `t` is a term with every binder annotated, or `Empty`. For an atomic goal it tries the hypotheses from the innermost outward and returns the first term it finds.

The search is a recursion over goals and the spines of hypotheses, and it returns the term it finds. A QVR deduction over judgments $\Gamma \vdash A$ would derive the same items. But the items of such a deduction are the judgments reachable from a goal that is known only at run time, and recovering a Church term from a derivation needs a proof witness for each rule without premises, such as the rule for $\mathbf{1}$. We thus state the search as a recursion. `member_type`, `subset` and `repeated` are defined with the standard library's `any` and `all`.

```qvr
import std.data as D
import lambda_calculus.syntax as S
import lambda_calculus.checking as C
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

```

## Tests

The test checks four judgments. Search finds terms for $a \to a$ and for $(a \times b) \to (b \times a)$, and the test checks that both terms are fully annotated. That the Church checker accepts what search finds is tested in [`lambda_calculus`](../lambda_calculus.qvr.md), through the agreement law of `logic`.

Search finds nothing for $a \to b$ or for Peirce's law $((a \to b) \to a) \to a$. In the search for Peirce's law, the only hypothesis that ends in $a$ is $(a \to b) \to a$, which needs an argument of type $a \to b$, and with $a$ added to the context no hypothesis has a spine that ends in $b$. None of the four judgments repeats a goal along a branch, so the first test does not exercise the loop check. The second test does. For the goal $(a \to a) \to a$, the hypothesis $a \to a$ asks for $a$ again in the same context, and search returns `Empty` only because it abandons the repeated goal. For the goal $a$ in the context $a \to a, a$, listed innermost first, the first hypothesis loops in the same way and the second proves the goal, so search returns the variable with index 1.

```qvr
define church_types(ctx : D.List[Lambda.Type], goal : Lambda.Type) : Bool !{} =
    let found <- inhabit(ctx, goal, D.Nil)
    case found
        Found(t) =>
            let full <- annotated(t)
            let typed <- C.PureChecking.checks(ctx, t, goal)
            return full && typed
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

# (a -> a) -> a: the hypothesis a -> a asks for the goal a again in the same
# context, so only the loop check ends the search.
define looping_goal() : Bool !{} =
    let a = Base("a")
    let found <- inhabit(D.Nil, Arrow(Arrow(a, a), a), D.Nil)
    case found
        Empty =>
            return true
        Found(_) =>
            return false

# Goal a in the context a -> a, a, innermost first: the first hypothesis loops,
# and the second proves the goal as the variable 1.
define loop_then_hypothesis() : Bool !{} =
    let a = Base("a")
    let ctx = D.Cons(Arrow(a, a), D.Cons(a, D.Nil))
    let found <- inhabit(ctx, a, D.Nil)
    case found
        Found(t) =>
            let same <- Lambda.Term.eq(t, Lambda.Term.var(1))
            let typed <- C.PureChecking.checks(ctx, t, a)
            return same && typed
        Empty =>
            return false

test "a goal met again on its branch is abandoned" =
    expect looping_goal()
    expect loop_then_hypothesis()
```
