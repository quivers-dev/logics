---
title: "Inhabitation by contraction-free sequents"
description: "A decision procedure for whether a type is inhabited in a context, stated as a contraction-free sequent calculus whose proofs are read as Church terms."
---

The inhabitation problem asks for a term of type $A$ in a context $\Gamma$, if there is one. Read as a logic, $\Gamma \vdash A$ holds when some term has type $A$ in $\Gamma$, and a term found is a proof of it. We state the search as a deduction whose items are sequents and read each proof the deduction finds as a Church term.

A sequent calculus for intuitionistic logic with the usual left rule for implication keeps the implication in the premise, so a goal-directed search can meet the same sequent again on a branch and needs a loop check to stop. The contraction-free calculus G4ip of [Dyckhoff (1992)](https://doi.org/10.2307/2275431) splits that rule by the shape of the implication's antecedent. Each premise of each rule is then smaller than the conclusion in a well-founded order on multisets of formulas, so the sequents reachable from a query are finite in number and a deduction over them has a finite closure. Search over that closure decides inhabitation without a loop check, and a refutation is the closure without the goal.

Contexts are multisets, and we take them so with the associativity and exchange of a [view](https://quivers.dev/reference/qvr/composable-deductions/) onto the deduction. A context is written `with(f(a), rest)`, with `nil` for the empty context. The laws relate the contexts that differ only in the order or bracketing of their hypotheses, so a rule that names one hypothesis of a context matches it wherever it occurs.

## The rules

The calculus has the right rules for the three connectives, an axiom for an atomic goal, the left rules for a product and for the unit, and four left rules for an implication, one for each shape of its antecedent. With $p$ an atom (a base type or a type variable),

$$
\frac{\Gamma, p, B \vdash C}{\Gamma, p, p \to B \vdash C}
\qquad
\frac{\Gamma, A \to (B \to D) \vdash C}{\Gamma, (A \times B) \to D \vdash C}
\qquad
\frac{\Gamma, D \vdash C}{\Gamma, \mathbf{1} \to D \vdash C}
\qquad
\frac{\Gamma, B \to D \vdash A \to B \qquad \Gamma, D \vdash C}{\Gamma, (A \to B) \to D \vdash C}.
$$

Search is goal directed. An item `need(G, C)` asks for the sequent $G \vdash C$, and `done(G, C)` records that it is proved. Each rule with premises is stated twice: an *opening* rule asks for each premise of the rule once its conclusion is asked for, and the rule proper concludes `done` from the question and the proved premises. The deduction thus derives only the sequents that a proof of the query could use.

The block below declares the theory of contexts, the rules as the deduction signature `Sequents`, the view `multisets` that takes contexts modulo the laws, and the deduction `G4ip`.

```qvr
import std.semiring
import std.data as D
import lambda_calculus.syntax as S
import lambda_calculus.checking as C
open S

object Domain : FinSet 1

#! The structure of a context: an associative and commutative pairing.
export theory Contexts
    sorts Side
    operations
        with : Side, Side -> Side
    equations
        associate : with(with(x, y), z) = with(x, with(y, z))
        exchange : with(x, y) = with(y, x)

#! The rules of G4ip for arrows, products and the unit, stated goal directed.
export deduction signature Sequents deriving (Fold)
    atoms need, done, nil
    constructor f : S.Lambda.Type -> Item
    constructor with : Item, Item -> Item
    rule arrow_open : need(G, S.Arrow(A, B)) |- need(with(f(A), G), B)
    rule arrow : need(G, S.Arrow(A, B)), done(with(f(A), G), B) |- done(G, S.Arrow(A, B))
    rule product_open_left : need(G, S.Product(A, B)) |- need(G, A)
    rule product_open_right : need(G, S.Product(A, B)) |- need(G, B)
    rule product : need(G, S.Product(A, B)), done(G, A), done(G, B) |- done(G, S.Product(A, B))
    rule unit : need(G, S.Unit) |- done(G, S.Unit)
    rule base_axiom : need(with(f(S.Base(P)), G), S.Base(P)) |- done(with(f(S.Base(P)), G), S.Base(P))
    rule var_axiom : need(with(f(S.Var(P)), G), S.Var(P)) |- done(with(f(S.Var(P)), G), S.Var(P))
    rule pair_left_open : need(with(f(S.Product(A, B)), G), C) |- need(with(f(A), with(f(B), G)), C)
    rule pair_left : need(with(f(S.Product(A, B)), G), C), done(with(f(A), with(f(B), G)), C) |- done(with(f(S.Product(A, B)), G), C)
    rule unit_left_open : need(with(f(S.Unit), G), C) |- need(G, C)
    rule unit_left : need(with(f(S.Unit), G), C), done(G, C) |- done(with(f(S.Unit), G), C)
    rule base_apply_open : need(with(f(S.Base(P)), with(f(S.Arrow(S.Base(P), B)), G)), C) |- need(with(f(S.Base(P)), with(f(B), G)), C)
    rule base_apply : need(with(f(S.Base(P)), with(f(S.Arrow(S.Base(P), B)), G)), C), done(with(f(S.Base(P)), with(f(B), G)), C) |- done(with(f(S.Base(P)), with(f(S.Arrow(S.Base(P), B)), G)), C)
    rule var_apply_open : need(with(f(S.Var(P)), with(f(S.Arrow(S.Var(P), B)), G)), C) |- need(with(f(S.Var(P)), with(f(B), G)), C)
    rule var_apply : need(with(f(S.Var(P)), with(f(S.Arrow(S.Var(P), B)), G)), C), done(with(f(S.Var(P)), with(f(B), G)), C) |- done(with(f(S.Var(P)), with(f(S.Arrow(S.Var(P), B)), G)), C)
    rule curry_open : need(with(f(S.Arrow(S.Product(A, B), D)), G), C) |- need(with(f(S.Arrow(A, S.Arrow(B, D))), G), C)
    rule curry : need(with(f(S.Arrow(S.Product(A, B), D)), G), C), done(with(f(S.Arrow(A, S.Arrow(B, D))), G), C) |- done(with(f(S.Arrow(S.Product(A, B), D)), G), C)
    rule unit_apply_open : need(with(f(S.Arrow(S.Unit, D)), G), C) |- need(with(f(D), G), C)
    rule unit_apply : need(with(f(S.Arrow(S.Unit, D)), G), C), done(with(f(D), G), C) |- done(with(f(S.Arrow(S.Unit, D)), G), C)
    rule nested_open_argument : need(with(f(S.Arrow(S.Arrow(A, B), D)), G), C) |- need(with(f(S.Arrow(B, D)), G), S.Arrow(A, B))
    rule nested_open_rest : need(with(f(S.Arrow(S.Arrow(A, B), D)), G), C) |- need(with(f(D), G), C)
    rule nested : need(with(f(S.Arrow(S.Arrow(A, B), D)), G), C), done(with(f(S.Arrow(B, D)), G), S.Arrow(A, B)), done(with(f(D), G), C) |- done(with(f(S.Arrow(S.Arrow(A, B), D)), G), C)

#! Contexts as multisets of hypotheses.
export view multisets : Contexts -> Sequents
    Side => Item
    with(x, y) => with(x, y)

#! G4ip over contexts taken modulo association and exchange.
export deduction G4ip[W = std.semiring.Boolean] : Domain -> Domain
    extends Sequents, multisets
```

## Terms from proofs

Each rule of G4ip is admissible in the typed lambda calculus, with a term for its conclusion built from the terms of its premises. The right rules build $\lambda x{:}A.\, t$, $\langle t, u \rangle$, and $\star$, and the axiom is the variable of the hypothesis. Writing $z$ for the hypothesis that a left rule takes apart and $f$ for an implication,

$$
\begin{gathered}
t[x := \pi_1 z,\ y := \pi_2 z] \ \text{for}\ A \times B, \qquad
t \ \text{for}\ \mathbf{1}, \qquad
t[y := f\, x] \ \text{for}\ p \to B, \\
t[g := \lambda a{:}A.\, \lambda b{:}B.\, f\, \langle a, b \rangle] \ \text{for}\ (A \times B) \to D, \qquad
t[d := f\, \star] \ \text{for}\ \mathbf{1} \to D, \\
u[d := f\, (s[h := \lambda b{:}B.\, f\, (\lambda a{:}A.\, b)])] \ \text{for}\ (A \to B) \to D,
\end{gathered}
$$

where in the last rule $s$ is the term of the first premise, of type $A \to B$, and $u$ that of the second. The term $\lambda b.\, f\, (\lambda a.\, b)$ has type $B \to D$, which is how the first premise uses the hypothesis $h$.

The interpretation `meaning` folds a certificate of `G4ip` into these terms. Terms use de Bruijn indices, and the variable of a hypothesis is its position in its context, counted from the left. A value `Proof(t, s)` pairs a term with the `Shape` of the context its variables index, a tree with a leaf for each hypothesis and `Nothing` for `nil`. The substitutions above become `shift`, which makes room for a variable, and `subst`, which replaces a variable and closes the gap, from the [syntax](syntax.qvr.md). Questions have no term and are read as `Asked`.

The certificate also records each use of a law, and the interpretation has a clause for each. Association rebrackets the shape and leaves the term alone. Exchange swaps two sister subtrees of the shape and the two blocks of variables they index, which `swap` does by moving the first block past the second one variable at a time. A certificate whose shapes do not fit its rules has the value `Unread`, which names the place where the reading failed.

```qvr
#! The hypotheses of a context, as a tree whose leaves index the variables.
export family Shape : Type deriving (Fold)
    constructor Hyp : Lambda.Type -> Shape
    constructor Nothing : Shape
    constructor Join : Shape, Shape -> Shape

#! The value of a certificate: a term over a context, or a question.
export family Meaning : Type
    constructor Asked : Meaning
    constructor Proof : Lambda.Term, Shape -> Meaning
    constructor Unread : String -> Meaning

family Path : Type deriving (Fold)
    constructor Here : Path
    constructor Down : Int, Path -> Path

define size(s : Shape) : Int !{} =
    Shape.fold[Int](one, zero, D.add_int, s)
where
    define one(a : Lambda.Type) : Int !{} =
        return 1
    define zero() : Int !{} =
        return 0

define leaves(s : Shape) : D.List[Lambda.Type] !{} =
    Shape.fold[D.List[Lambda.Type]](single, empty, both, s)
where
    define both(xs : D.List[Lambda.Type], ys : D.List[Lambda.Type]) : D.List[Lambda.Type] !{} =
        D.append[Lambda.Type](xs, ys)
    define single(a : Lambda.Type) : D.List[Lambda.Type] !{} =
        return D.Cons(a, D.Nil)
    define empty() : D.List[Lambda.Type] !{} =
        return D.Nil

# A shape as the test that another shape is built the same way.
family Match : Type = Shape -> Bool !{}

# Whether two shapes are equal: the derived fold of s into a test on u.
define same_shape(s : Shape, u : Shape) : Bool !{} =
    let matches <- Shape.fold[Match](hypothesis, nothing, join, s)
    matches(u)
where
    define hypothesis(a : Lambda.Type) : Match !{} =
        return here
    where
        define here(v : Shape) : Bool !{} =
            case v
                Hyp(b) =>
                    Lambda.Type.eq(a, b)
                Nothing =>
                    return false
                Join(_, _) =>
                    return false
    define nothing() : Match !{} =
        return here
    where
        define here(v : Shape) : Bool !{} =
            case v
                Nothing =>
                    return true
                Hyp(_) =>
                    return false
                Join(_, _) =>
                    return false
    define join(x : Match, y : Match) : Match !{} =
        return here
    where
        define here(v : Shape) : Bool !{} =
            case v
                Join(l, r) =>
                    let one <- x(l)
                    let two <- y(r)
                    return one && two
                Hyp(_) =>
                    return false
                Nothing =>
                    return false

# The shape of a context, as a fold of its item: questions and answers have none.
define shape_of(item : G4ip.Item) : D.Option[Shape] !{} =
    G4ip.Item.fold[D.Option[Shape]](question, answer, empty, hypothesis, joined, item)
where
    define question(g : D.Option[Shape], c : S.Lambda.Type) : D.Option[Shape] !{} =
        return D.None
    define answer(g : D.Option[Shape], c : S.Lambda.Type) : D.Option[Shape] !{} =
        return D.None
    define empty() : D.Option[Shape] !{} =
        return D.Some(Nothing)
    define hypothesis(a : S.Lambda.Type) : D.Option[Shape] !{} =
        return D.Some(Hyp(a))
    define joined(l : D.Option[Shape], r : D.Option[Shape]) : D.Option[Shape] !{} =
        case (l, r)
            (D.Some(p), D.Some(q)) =>
                return D.Some(Join(p, q))
            _ =>
                return D.None

# Move variable i to position j > i; the variables between move down one.
define move_up(t : Lambda.Term, i : Int, j : Int) : Lambda.Term !{} =
    let u <- Lambda.Term.shift.Term(t, j + 1, 1)
    Lambda.Term.subst.Term(u, i, Lambda.Term.var(j))

# Move variable j to position i < j; the variables between move up one.
define move_down(t : Lambda.Term, j : Int, i : Int) : Lambda.Term !{} =
    let u <- Lambda.Term.shift.Term(t, i, 1)
    Lambda.Term.subst.Term(u, j + 1, Lambda.Term.var(i))

# Exchange the blocks [o, o + m) and [o + m, o + m + n) of variables.
define swap(t : Lambda.Term, o : Int, m : Int, n : Int) : Lambda.Term !{} =
    let steps <- D.range(0, m)
    D.fold_left[Int, Lambda.Term](once, t, steps)
where
    define once(acc : Lambda.Term, k : Int) : Lambda.Term !{} =
        move_up(acc, o, o + m + n - 1)

# A path as the exchange it makes in a shape whose first leaf indexes the variable at the offset.
family Exchange : Type = Shape * Int -> Meaning !{}

# The exchange of the two sister subtrees at `path` in `s`, of the term `t` whose variables from
# `o` index the leaves of `s`: the derived fold of the path.
define swap_at(t : Lambda.Term, s : Shape, path : Path, o : Int) : Meaning !{} =
    let exchange <- Path.fold[Exchange](here, down, path)
    exchange(s, o)
where
    define here() : Exchange !{} =
        return at
    where
        define at(u : Shape, offset : Int) : Meaning !{} =
            case u
                Join(l, r) =>
                    let m <- size(l)
                    let n <- size(r)
                    let swapped <- swap(t, offset, m, n)
                    return Proof(swapped, Join(r, l))
                Hyp(_) =>
                    return Unread("exchange")
                Nothing =>
                    return Unread("exchange")
    define down(i : Int, rest : Exchange) : Exchange !{} =
        return at
    where
        define at(u : Shape, offset : Int) : Meaning !{} =
            case u
                Join(l, r) =>
                    if i == 0 then
                        let inner <- rest(l, offset)
                        rebuilt(inner, r, true)
                    else
                        if i == 1 then
                            let m <- size(l)
                            let inner <- rest(r, offset + m)
                            rebuilt(inner, l, false)
                        else
                            return Unread("exchange")
                Hyp(_) =>
                    return Unread("exchange")
                Nothing =>
                    return Unread("exchange")
    # The exchange inside one side, with the other side put back beside it.
    define rebuilt(inner : Meaning, other : Shape, on_left : Bool) : Meaning !{} =
        case inner
            Proof(u, side) =>
                if on_left then
                    return Proof(u, Join(side, other))
                else
                    return Proof(u, Join(other, side))
            Asked =>
                return inner
            Unread(_) =>
                return inner

# A path as the association it makes in a shape.
family Rebracket : Type = Shape -> D.Option[Shape] !{}

# The shape `s` with the fork at `path` associated forward or backward, or None when the shape
# there does not have the form the step needs: the derived fold of the path.
define associate_at(forward : Bool, s : Shape, path : Path) : D.Option[Shape] !{} =
    let rebracket <- Path.fold[Rebracket](here, down, path)
    rebracket(s)
where
    define here() : Rebracket !{} =
        return at
    where
        define at(u : Shape) : D.Option[Shape] !{} =
            case u
                Join(l, r) =>
                    if forward then
                        case l
                            Join(x, y) =>
                                return D.Some(Join(x, Join(y, r)))
                            Hyp(_) =>
                                return D.None
                            Nothing =>
                                return D.None
                    else
                        case r
                            Join(y, z) =>
                                return D.Some(Join(Join(l, y), z))
                            Hyp(_) =>
                                return D.None
                            Nothing =>
                                return D.None
                Hyp(_) =>
                    return D.None
                Nothing =>
                    return D.None
    define down(i : Int, rest : Rebracket) : Rebracket !{} =
        return at
    where
        define at(u : Shape) : D.Option[Shape] !{} =
            case u
                Join(l, r) =>
                    if i == 0 then
                        let moved <- rest(l)
                        case moved
                            D.Some(x) =>
                                return D.Some(Join(x, r))
                            D.None =>
                                return D.None
                    else
                        if i == 1 then
                            let moved <- rest(r)
                            case moved
                                D.Some(x) =>
                                    return D.Some(Join(l, x))
                                D.None =>
                                    return D.None
                        else
                            return D.None
                Hyp(_) =>
                    return D.None
                Nothing =>
                    return D.None

deriving (Fold) for G4ip.StructuralPosition

# The position a certificate records for a step, as a path.
define path_of(p : G4ip.StructuralPosition) : Path !{} =
    G4ip.StructuralPosition.fold[Path](end, next, p)
where
    define end() : Path !{} =
        return Here
    define next(i : Int, rest : Path) : Path !{} =
        return Down(i, rest)

# A law acts on done(G, C) at slot 0 of the item, then inside G.
define exchanged(v : Meaning, d : String, s : G4ip.StructuralSubstitution, p : G4ip.StructuralPosition) : Meaning !{} =
    let path <- path_of(p)
    case (v, path)
        (Proof(t, shape), Down(0, Down(0, inner))) =>
            swap_at(t, shape, inner, 0)
        (Proof(_, _), _) =>
            return Unread("exchange")
        _ =>
            return v

#! Whether a certificate's step runs its law forward, from a direction the certificate records
#! as a string, or None for a string other than "forward" and "backward".
define forward_step(d : String) : D.Option[Bool] !{} =
    if d == "forward" then
        return D.Some(true)
    else
        if d == "backward" then
            return D.Some(false)
        else
            return D.None

define associated(v : Meaning, d : String, s : G4ip.StructuralSubstitution, p : G4ip.StructuralPosition) : Meaning !{} =
    let path <- path_of(p)
    let direction <- forward_step(d)
    case (v, path, direction)
        (Proof(t, shape), Down(0, Down(0, inner)), D.Some(forward)) =>
            let moved <- associate_at(forward, shape, inner)
            case moved
                D.Some(u) =>
                    return Proof(t, u)
                D.None =>
                    return Unread("associate")
        (Proof(_, _), _, D.None) =>
            return Unread("associate")
        (Proof(_, _), _, D.Some(_)) =>
            return Unread("associate")
        (Asked, _, _) =>
            return v
        (Unread(_), _, _) =>
            return v

define asked(v : Meaning) : Meaning !{} =
    return Asked

define asked_fact(item : G4ip.Item, index : Int) : Meaning !{} =
    return Asked

define unread(name : String, body : Meaning) : Meaning !{} =
    case body
        Proof(_, _) =>
            return Unread(name)
        _ =>
            return body

define arrow(v : Meaning, body : Meaning) : Meaning !{} =
    case body
        Proof(t, Join(Hyp(a), g)) =>
            return Proof(Lam(Given(a), t), g)
        _ =>
            unread("arrow", body)

define product(v : Meaning, l : Meaning, r : Meaning) : Meaning !{} =
    case (l, r)
        (Proof(t, g), Proof(u, h)) =>
            let same <- same_shape(g, h)
            if same then
                return Proof(Pair(t, u), g)
            else
                return Unread("product")
        (Proof(_, _), _) =>
            return r
        _ =>
            return l

define with_context(g : G4ip.Item, t : Lambda.Term, front : D.Option[Lambda.Type]) : Meaning !{} =
    let s <- shape_of(g)
    case (s, front)
        (D.Some(u), D.Some(a)) =>
            return Proof(t, Join(Hyp(a), u))
        (D.Some(u), D.None) =>
            return Proof(t, u)
        (D.None, _) =>
            return Unread("context")

define unit(g : G4ip.Item, v : Meaning) : Meaning !{} =
    with_context(g, Star, D.None)

define base_axiom(p : String, g : G4ip.Item, v : Meaning) : Meaning !{} =
    with_context(g, Lambda.Term.var(0), D.Some(Base(p)))

define var_axiom(p : String, g : G4ip.Item, v : Meaning) : Meaning !{} =
    with_context(g, Lambda.Term.var(0), D.Some(Var(p)))

define pair_left(v : Meaning, body : Meaning) : Meaning !{} =
    case body
        Proof(t, Join(Hyp(a), Join(Hyp(b), g))) =>
            let u <- Lambda.Term.shift.Term(t, 2, 1)
            let w <- Lambda.Term.subst.Term(u, 1, Snd(Lambda.Term.var(1)))
            let x <- Lambda.Term.subst.Term(w, 0, Fst(Lambda.Term.var(0)))
            return Proof(x, Join(Hyp(Product(a, b)), g))
        _ =>
            unread("pair_left", body)

define unit_left(v : Meaning, body : Meaning) : Meaning !{} =
    case body
        Proof(t, g) =>
            let u <- Lambda.Term.shift.Term(t, 0, 1)
            return Proof(u, Join(Hyp(Unit), g))
        _ =>
            return body

define apply(v : Meaning, body : Meaning) : Meaning !{} =
    case body
        Proof(t, Join(Hyp(a), Join(Hyp(b), g))) =>
            let u <- Lambda.Term.shift.Term(t, 1, 1)
            let w <- Lambda.Term.subst.Term(u, 2, App(Lambda.Term.var(1), Lambda.Term.var(0)))
            return Proof(w, Join(Hyp(a), Join(Hyp(Arrow(a, b)), g)))
        _ =>
            unread("apply", body)

define curry(v : Meaning, body : Meaning) : Meaning !{} =
    case body
        Proof(t, Join(Hyp(Arrow(a, Arrow(b, d))), g)) =>
            let u <- Lambda.Term.shift.Term(t, 1, 1)
            let uncurried = Lam(Given(a), Lam(Given(b), App(Lambda.Term.var(2), Pair(Lambda.Term.var(1), Lambda.Term.var(0)))))
            let w <- Lambda.Term.subst.Term(u, 0, uncurried)
            return Proof(w, Join(Hyp(Arrow(Product(a, b), d)), g))
        _ =>
            unread("curry", body)

define unit_apply(v : Meaning, body : Meaning) : Meaning !{} =
    case body
        Proof(t, Join(Hyp(d), g)) =>
            let u <- Lambda.Term.shift.Term(t, 1, 1)
            let w <- Lambda.Term.subst.Term(u, 0, App(Lambda.Term.var(0), Star))
            return Proof(w, Join(Hyp(Arrow(Unit, d)), g))
        _ =>
            unread("unit_apply", body)

define nested(a : Lambda.Type, b : Lambda.Type, d : Lambda.Type, g : G4ip.Item, c : Lambda.Type, v : Meaning, left : Meaning, right : Meaning) : Meaning !{} =
    case (left, right)
        (Proof(s, Join(Hyp(_), h)), Proof(u, Join(Hyp(_), k))) =>
            let same <- same_shape(h, k)
            if same then
                let lifted <- Lambda.Term.shift.Term(s, 1, 1)
                let rest = Lam(Given(b), App(Lambda.Term.var(1), Lam(Given(a), Lambda.Term.var(1))))
                let argument <- Lambda.Term.subst.Term(lifted, 0, rest)
                let body <- Lambda.Term.shift.Term(u, 1, 1)
                let w <- Lambda.Term.subst.Term(body, 0, App(Lambda.Term.var(0), argument))
                return Proof(w, Join(Hyp(Arrow(Arrow(a, b), d)), h))
            else
                return Unread("nested")
        (Proof(_, Join(Hyp(_), _)), Proof(_, _)) =>
            return Unread("nested")
        (Proof(_, _), Proof(_, _)) =>
            return Unread("nested")
        (Proof(_, _), _) =>
            return right
        _ =>
            return left

#! The Church term of a certificate of G4ip, over the context it proves.
export interpret meaning : G4ip -> Meaning
    rule arrow_open = asked
    rule arrow = arrow
    rule product_open_left = asked
    rule product_open_right = asked
    rule product = product
    rule unit = unit
    rule base_axiom = base_axiom
    rule var_axiom = var_axiom
    rule pair_left_open = asked
    rule pair_left = pair_left
    rule unit_left_open = asked
    rule unit_left = unit_left
    rule base_apply_open = asked
    rule base_apply = apply
    rule var_apply_open = asked
    rule var_apply = apply
    rule curry_open = asked
    rule curry = curry
    rule unit_apply_open = asked
    rule unit_apply = unit_apply
    rule nested_open_argument = asked
    rule nested_open_rest = asked
    rule nested = nested
    rule associate = associated
    rule exchange = exchanged
    axiom fact = asked_fact
```

## Search

`inhabit(ctx, goal)` takes a context, innermost first, so that the variable $i$ of a term has the type at position $i$, and a goal. It asks `G4ip` for the sequent and returns `Found(t)` with a term whose every binder is annotated, or `Empty` when the closure has no proof. `Incomplete` reports the limit, on items or on work, at which search stopped, and `RefusedQuery` reports a query that the deduction refuses. `Unread` reports a certificate from which no term in the given context could be read.

The proof found may prove the sequent with its hypotheses in another order, since the laws relate the two, and so the variables of its term index the leaves of its `Shape` in that order. `reorder` moves each variable to the position of its type in the query, taking for each position the first unused hypothesis of that type. Two hypotheses of one type may thus trade variables, which leaves the term's type unchanged.

```qvr
#! The outcome of inhabitation search.
export family Search : Type
    constructor Found : Lambda.Term -> Search
    constructor Empty : Search
    constructor Incomplete : String -> Search
    constructor RefusedQuery : String -> Search
    constructor Unread : String -> Search

#! The context with the given hypotheses, innermost first.
export define context(types : D.List[Lambda.Type]) : G4ip.Item !{} =
    D.List.fold[Lambda.Type, G4ip.Item](none, add, types)
where
    define none() : G4ip.Item !{} =
        return G4ip.nil
    define add(a : Lambda.Type, rest : G4ip.Item) : G4ip.Item !{} =
        return G4ip.with(G4ip.f(a), rest)

#! The first position at or after k of a hypothesis of type a, or None when there is none.
define position(xs : D.List[Lambda.Type], a : Lambda.Type, k : Int) : D.Option[Int] !{} =
    let count <- D.length[Lambda.Type](xs)
    let numbers <- D.range(0, count)
    let indexed <- D.zip[Int, Lambda.Type](numbers, xs)
    let found <- D.find[Int * Lambda.Type](usable, indexed)
    case found
        D.Some((i, _)) =>
            return D.Some(i)
        D.None =>
            return D.None
where
    define usable(entry : Int * Lambda.Type) : Bool !{} =
        let (i, x) = entry
        let same <- Lambda.Type.eq(x, a)
        return same && i >= k

#! The term with its variables moved from the order of `found` to that of `wanted`, or None
#! when `found` has no unused hypothesis of the type at some position of `wanted`.
define reorder(t : Lambda.Term, found : D.List[Lambda.Type], wanted : D.List[Lambda.Type]) : D.Option[Lambda.Term] !{} =
    let count <- D.length[Lambda.Type](wanted)
    let numbers <- D.range(0, count)
    let indexed <- D.zip[Int, Lambda.Type](numbers, wanted)
    let placed <- D.fold_left[Int * Lambda.Type, D.Option[Lambda.Term * D.List[Lambda.Type]]](place, D.Some((t, found)), indexed)
    case placed
        D.Some((u, _)) =>
            return D.Some(u)
        D.None =>
            return D.None
where
    define place(acc : D.Option[Lambda.Term * D.List[Lambda.Type]], entry : Int * Lambda.Type) : D.Option[Lambda.Term * D.List[Lambda.Type]] !{} =
        case acc
            D.None =>
                return D.None
            D.Some((term, order)) =>
                let (k, a) = entry
                let at <- position(order, a, k)
                case at
                    D.None =>
                        return D.None
                    D.Some(p) =>
                        if p > k then
                            let moved <- move_down(term, p, k)
                            let front <- D.take[Lambda.Type](k, order)
                            let after <- D.drop[Lambda.Type](k, order)
                            let middle <- D.take[Lambda.Type](p - k, after)
                            let back <- D.drop[Lambda.Type](p + 1, order)
                            let rest <- D.append[Lambda.Type](D.Cons(a, middle), back)
                            let all <- D.append[Lambda.Type](front, rest)
                            return D.Some((moved, all))
                        else
                            return D.Some((term, order))

#! Search for a Church term of type `goal` in `ctx`, innermost first.
export define inhabit(ctx : D.List[Lambda.Type], goal : Lambda.Type) : Search !{} =
    let g <- context(ctx)
    let facts = G4ip.weighted_cons(G4ip.need(g, goal), true, G4ip.weighted_nil)
    let r <- G4ip.Certificate.search(facts, G4ip.done(g, goal), 20000, 2000000, G4ip.SearchOrder.Earliest)
    case r
        G4ip.WitnessResult.Proved(proof) =>
            let m <- meaning(proof)
            case m
                Proof(t, s) =>
                    let order <- leaves(s)
                    let u <- reorder(t, order, ctx)
                    case u
                        D.Some(v) =>
                            return Found(v)
                        D.None =>
                            return Unread("reorder")
                Asked =>
                    return Unread("question")
                Unread(why) =>
                    return Unread(why)
        G4ip.WitnessResult.Refuted =>
            return Empty
        G4ip.WitnessResult.Incomplete(why) =>
            return Incomplete(why)
        G4ip.WitnessResult.Invalid_query(why) =>
            return RefusedQuery(why)
        G4ip.WitnessResult.Valid =>
            return Unread("search answered with a check result")
        G4ip.WitnessResult.Invalid_certificate(_, _) =>
            return Unread("search answered with a check result")
```

## Tests

The first test checks four judgments. Search finds terms for $a \to a$ and for $(a \times b) \to (b \times a)$, and the test checks that both terms are fully annotated and that the Church checker accepts them. Search finds nothing for $a \to b$ or for Peirce's law $((a \to b) \to a) \to a$.

The second test concerns the judgments on which a search with the usual left rule for implication meets a goal again on a branch. For the goal $(a \to a) \to a$ the closure has no proof, and for the goal $a$ in the context $a \to a, a$, listed innermost first, search returns the variable with index 1. The third test exercises each left rule and both laws: every term found is checked against its sequent, and a context whose hypotheses must be reordered before the rules apply still gives a term over the hypotheses in their query order.

```qvr
define church_types(ctx : D.List[Lambda.Type], goal : Lambda.Type) : Bool !{} =
    let found <- inhabit(ctx, goal)
    case found
        Found(t) =>
            let full <- annotated(t)
            let typed <- C.PureChecking.checks(ctx, t, goal)
            return full && typed
        _ =>
            return false

define searches() : Bool !{} =
    let a = Base("a")
    let b = Base("b")
    let identity <- church_types(D.Nil, Arrow(a, a))
    let swapped <- church_types(D.Nil, Arrow(Product(a, b), Product(b, a)))
    let none <- inhabit(D.Nil, Arrow(a, b))
    let peirce <- inhabit(D.Nil, Arrow(Arrow(Arrow(a, b), a), a))
    case (none, peirce)
        (Empty, Empty) =>
            return identity && swapped
        _ =>
            return false

test "search decides inhabitation" =
    expect searches()

# (a -> a) -> a: the hypothesis a -> a asks for the goal a again in the same
# context under the usual left rule.
define looping_goal() : Bool !{} =
    let a = Base("a")
    let found <- inhabit(D.Nil, Arrow(Arrow(a, a), a))
    case found
        Empty =>
            return true
        _ =>
            return false

# Goal a in the context a -> a, a, innermost first: the variable 1.
define loop_then_hypothesis() : Bool !{} =
    let a = Base("a")
    let ctx = D.Cons(Arrow(a, a), D.Cons(a, D.Nil))
    let found <- inhabit(ctx, a)
    case found
        Found(t) =>
            let same <- Lambda.Term.eq(t, Lambda.Term.var(1))
            let typed <- C.PureChecking.checks(ctx, t, a)
            return same && typed
        _ =>
            return false

test "a goal met again on its branch needs no loop check" =
    expect looping_goal()
    expect loop_then_hypothesis()

define checked(ctx : D.List[Lambda.Type], goal : Lambda.Type) : Bool !{} =
    let found <- inhabit(ctx, goal)
    case found
        Found(t) =>
            C.PureChecking.checks(ctx, t, goal)
        _ =>
            return false

test "every left rule and law gives a term of its sequent" =
    let a = Base("a")
    let b = Base("b")
    let c = Base("c")
    let x = Var("x")
    expect checked(D.Nil, Arrow(Arrow(Arrow(a, a), b), b))
    expect checked(D.Cons(b, D.Cons(Arrow(a, Arrow(b, c)), D.Cons(a, D.Nil))), c)
    expect checked(D.Nil, Arrow(Arrow(Product(a, b), c), Arrow(a, Arrow(b, c))))
    expect checked(D.Nil, Arrow(Arrow(Unit, a), a))
    expect checked(D.Nil, Arrow(Product(a, Unit), a))
    expect checked(D.Cons(Arrow(x, a), D.Cons(x, D.Nil)), a)
    expect checked(D.Nil, Unit)
    expect inhabit(D.Nil, Arrow(a, a)) == Found(Lam(Given(a), Lambda.Term.var(0)))

# Association in either direction at a node both of whose children are joins, and inside a
# subtree; a law that does not fit the shape at the path, an unknown direction, and a context
# with no hypothesis of a wanted type have no result.
test "shapes are equal exactly when they are built the same way" =
    let a = Hyp(Base("a"))
    let b = Hyp(Base("b"))
    expect same_shape(Join(a, Nothing), Join(a, Nothing))
    expect not same_shape(Join(a, b), Join(a, a))
    expect not same_shape(Join(b, a), Join(a, a))
    expect not same_shape(Nothing, a)
    expect not same_shape(a, Nothing)
    expect not same_shape(a, b)
    expect not same_shape(Join(a, b), a)

define refused_exchange(result : Meaning) : Bool !{} =
    case result
        Unread(reason) =>
            return reason == "exchange"
        _ =>
            return false

test "association, exchange, step directions and reordering give exact results or none" =
    let a = Hyp(Base("a"))
    let b = Hyp(Base("b"))
    let c = Hyp(Base("c"))
    let d = Hyp(Base("d"))
    let x = Base("a")
    let y = Base("b")
    let four = Join(Join(a, b), Join(c, d))
    expect associate_at(true, four, Here) == D.Some(Join(a, Join(b, Join(c, d))))
    expect associate_at(false, four, Here) == D.Some(Join(Join(Join(a, b), c), d))
    expect associate_at(false, Join(a, Join(b, c)), Down(1, Here)) == D.None
    expect associate_at(true, Join(d, Join(Join(a, b), c)), Down(1, Here)) == D.Some(Join(d, Join(a, Join(b, c))))
    expect associate_at(true, Join(a, b), Here) == D.None
    expect associate_at(false, Join(a, Join(b, Join(c, d))), Down(2, Here)) == D.None
    expect refused_exchange(swap_at(Lambda.Term.var(0), Join(a, Join(b, c)), Down(2, Here), 0))
    expect forward_step("forward") == D.Some(true)
    expect forward_step("backward") == D.Some(false)
    expect forward_step("sideways") == D.None
    expect reorder(Lambda.Term.var(0), D.Cons(y, D.Cons(x, D.Nil)), D.Cons(x, D.Cons(y, D.Nil))) == D.Some(Lambda.Term.var(1))
    expect reorder(Lambda.Term.var(0), D.Cons(x, D.Nil), D.Cons(y, D.Nil)) == D.None
```

## References

- Dyckhoff, R. (1992). Contraction-free sequent calculi for intuitionistic logic. *Journal of Symbolic Logic*, 57(3), 795–807. [doi:10.2307/2275431](https://doi.org/10.2307/2275431)
