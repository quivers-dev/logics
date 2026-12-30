---
title: "Lambek formulas in first-order linear logic"
description: "Moot and Piazza's translation of Lambek judgments into MILL1, placing each formula between string positions and refusing connectives it cannot translate."
---

A logic without order has to encode where a word occurs in some other way. [Moot and Piazza (2001)](https://doi.org/10.1023/A:1008399708659) translate the Lambek calculus into [MILL1](first_order/prover.qvr.md) by giving every atom two arguments, the string positions between which its constituent lies. A formula that spans the string from position $l$ to position $r$ is translated by the following four clauses.

$$
\lVert p\rVert^{l,r} = p(l, r), \qquad
\lVert A \bullet B\rVert^{l,r} = \exists x.\ \lVert A\rVert^{l,x} \otimes \lVert B\rVert^{x,r},
$$

$$
\lVert A / B\rVert^{l,r} = \forall x.\ \lVert B\rVert^{r,x} \multimap \lVert A\rVert^{l,x}, \qquad
\lVert B \backslash A\rVert^{l,r} = \forall x.\ \lVert B\rVert^{x,l} \multimap \lVert A\rVert^{x,r}.
$$

The product quantifies existentially over its interior boundary, and either slash quantifies universally over the far end of its argument. Each clause introduces one binder, and so both endpoints are shifted past it in the de Bruijn representation.

The translation is generic in the language of formulas, as the [sequent calculi](../../../substructural_logic/src/substructural_logic/sequents.qvr.md) are, and it needs a predicate name for each atom. It covers the two slashes and the product in the plain binary mode. A named mode, a modality, the unit and an additive have no clause, and the translation refuses a formula that contains one and names the subformula.

A judgment $A_1 \circ \dots \circ A_n \vdash C$ becomes $\lVert A_1\rVert^{0,1}, \dots, \lVert A_{n-1}\rVert^{n-2,n-1}, \lVert A_n\rVert^{n-1,\omega} \vdash \lVert C\rVert^{0,\omega}$, with the positions as constants and $\omega$ the constant `end`. The last position has its own name because a context and a goal are translated separately, and the goal must end where the context does whatever the length of the context. The bracketing of the antecedent is forgotten, and a bracket or a fork of a named mode in the antecedent is refused. An empty antecedent gives a goal from 0 to $\omega$ with no hypothesis between them. For instance, the image of $a \backslash a$ is then $\forall x.\ a(x, 0) \multimap a(x, \omega)$, which is not provable, in agreement with $\mathbf{L}$.

The block below declares the signature `AtomPredicates`, through which a client names the predicate of each atom, and the family `Unplaced` of refusals. It then opens the module `Positions(F, P)`. `place(a, l, r)` translates one formula between two terms, `context_of` translates an antecedent and `goal_of` a goal, and `ToMILL1` packages the last two as a translation in the sense of `logic.translation`. Each returns `Unpredicated` for an atom with no predicate, `Untranslatable` for a formula outside the fragment, or `OutsideStructure` for an antecedent with a bracket or a named fork.

```qvr
# Positions(F, P) places the hypotheses of a structure in Sequents(F)
# between successive string positions.
import std.data as D
import logic as L
import logic.translation as T
import substructural_logic as SL
import substructural_logic.sequents as S
import substructural_logic.sequent_logics as K
import linear_logic as M
import linear_logic.first_order as FO

#! A predicate name for each atom of a language of formulas.
export signature AtomPredicates
    family Formula : Type
    define predicate(a : Formula) : D.Option[String] !{}

#! Why a formula or an antecedent has no translation.
export family Unplaced[Fm : Type] : Type
    constructor Unpredicated : Fm -> Unplaced[Fm]
    constructor Untranslatable : Fm -> Unplaced[Fm]
    constructor OutsideStructure : Unplaced[Fm]

#! The translation of a language of formulas into MILL1.
export module Positions(F : SL.Formulas, P : AtomPredicates with family Formula = F.Formula)
    export module Calc = S.Sequents(F)

    define plain(m : F.Mode) : Bool !{} =
        let p <- F.plain()
        F.same_mode(m, p)

    define is_rightward(d : F.Direction) : Bool !{} =
        let r <- F.rightward()
        F.same_direction(d, r)

    define is_leftward(d : F.Direction) : Bool !{} =
        let l <- F.leftward()
        F.same_direction(d, l)

    #! The formula spanning l to r; l and r are terms under the binders met so
    #! far.
    export define place(a : F.Formula, l : M.Logic.Term, r : M.Logic.Term) : D.Result[Unplaced[F.Formula], M.Logic.Formula] !{} =
        let shape <- F.view(a)
        let x = M.Logic.Term.var(0)
        let i <- M.Logic.Term.shift.Term(l, 0, 1)
        let j <- M.Logic.Term.shift.Term(r, 0, 1)
        case shape
            SL.Atomic =>
                let name <- P.predicate(a)
                case name
                    D.Some(n) =>
                        let atom <- M.span(n, l, r)
                        return D.Ok(atom)
                    D.None =>
                        return D.Err(Unpredicated(a))
            SL.Product(m, left, right) =>
                let ok <- plain(m)
                if ok then
                    let one <- place(left, i, x)
                    let two <- place(right, x, j)
                    case (one, two)
                        (D.Ok(p), D.Ok(q)) =>
                            return D.Ok(M.Exists(M.Tensor(p, q)))
                        (D.Err(e), _) =>
                            return D.Err(e)
                        (_, D.Err(e)) =>
                            return D.Err(e)
                else
                    return D.Err(Untranslatable(a))
            SL.Residual(d, m, result, argument) =>
                let ok <- plain(m)
                let rightward <- is_rightward(d)
                let leftward <- is_leftward(d)
                if ok && rightward then
                    division(argument, result, j, x, i, x)
                else
                    if ok && leftward then
                        division(argument, result, x, i, x, j)
                    else
                        return D.Err(Untranslatable(a))
            SL.Unit =>
                return D.Err(Untranslatable(a))
            SL.Diamond(_, _) =>
                return D.Err(Untranslatable(a))
            SL.Box(_, _) =>
                return D.Err(Untranslatable(a))
            SL.Meet(_, _) =>
                return D.Err(Untranslatable(a))
            SL.Join(_, _) =>
                return D.Err(Untranslatable(a))
    where
        define division(argument : F.Formula, result : F.Formula, start : M.Logic.Term, stop : M.Logic.Term, out_l : M.Logic.Term, out_r : M.Logic.Term) : D.Result[Unplaced[F.Formula], M.Logic.Formula] !{} =
            let first <- place(argument, start, stop)
            let second <- place(result, out_l, out_r)
            case (first, second)
                (D.Ok(p), D.Ok(q)) =>
                    return D.Ok(M.All(M.Implies(p, q)))
                (D.Err(e), _) =>
                    return D.Err(e)
                (_, D.Err(e)) =>
                    return D.Err(e)

    #! The constant for position i.
    export define boundary(i : Int) : M.Logic.Term !{} =
        let label <- D.show_int(i)
        M.constant(label)

    #! The constant for the right end of a judgment.
    export define right_end() : M.Logic.Term !{} =
        M.constant("end")

    # The hypotheses of an antecedent, left to right, refusing brackets and
    # forks of a named mode.
    define hypotheses(x : Calc.Structure) : D.Result[Unplaced[F.Formula], D.List[F.Formula]] !{} =
        case x
            Calc.Empty =>
                return D.Ok(D.Nil)
            Calc.Hyp(a) =>
                return D.Ok(D.Cons(a, D.Nil))
            Calc.Bracket(_, _) =>
                return D.Err(OutsideStructure)
            Calc.Combine(m, y, z) =>
                let ok <- plain(m)
                let left <- hypotheses(y)
                let right <- hypotheses(z)
                case (left, right)
                    (D.Ok(ls), D.Ok(rs)) =>
                        if ok then
                            let both <- D.append[F.Formula](ls, rs)
                            return D.Ok(both)
                        else
                            return D.Err(OutsideStructure)
                    (D.Err(e), _) =>
                        return D.Err(e)
                    (_, D.Err(e)) =>
                        return D.Err(e)

    # Place each hypothesis from position i; the last ends at the right end.
    define positions(xs : D.List[F.Formula], i : Int) : D.Result[Unplaced[F.Formula], D.List[M.Logic.Formula]] !{} =
        case xs
            D.Nil =>
                return D.Ok(D.Nil)
            D.Cons(a, rest) =>
                let start <- boundary(i)
                let last <- right_end()
                let next <- boundary(i + 1)
                let stop <- ends(rest, next, last)
                let item <- place(a, start, stop)
                let tail <- positions(rest, i + 1)
                case (item, tail)
                    (D.Ok(h), D.Ok(t)) =>
                        return D.Ok(D.Cons(h, t))
                    (D.Err(e), _) =>
                        return D.Err(e)
                    (_, D.Err(e)) =>
                        return D.Err(e)

    define ends(rest : D.List[F.Formula], next : M.Logic.Term, last : M.Logic.Term) : M.Logic.Term !{} =
        case rest
            D.Nil =>
                return last
            D.Cons(_, _) =>
                return next

    #! The hypotheses of an antecedent, placed in order.
    export define context_of(x : Calc.Structure) : D.Result[Unplaced[F.Formula], D.List[M.Logic.Formula]] !{} =
        let found <- hypotheses(x)
        case found
            D.Ok(xs) =>
                positions(xs, 0)
            D.Err(e) =>
                return D.Err(e)

    #! A goal, placed from 0 to the right end.
    export define goal_of(a : F.Formula) : D.Result[Unplaced[F.Formula], M.Logic.Formula] !{} =
        let start <- boundary(0)
        let stop <- right_end()
        place(a, start, stop)

    family LambekSource : Type = F.Formula
    family LambekContext : Type = Calc.Structure
    family Linear : Type = M.Logic.Formula
    family Refusal : Type = Unplaced[F.Formula]

    #! The translation of judgments.
    export module ToMILL1
        export family Source : Type = LambekSource
        export family Target : Type = Linear
        export family SourceContext : Type = LambekContext
        export family TargetContext : Type = D.List[M.Logic.Formula]
        export family Problem : Type = Refusal
        export define formula(a : F.Formula) : D.Result[Unplaced[F.Formula], M.Logic.Formula] !{} =
            goal_of(a)
        export define context(g : Calc.Structure) : D.Result[Unplaced[F.Formula], D.List[M.Logic.Formula]] !{} =
            context_of(g)
```

## Translating both slashes and product

The tests instantiate the translation at the Lambek formulas of `substructural_logic.sequent_logics`, with each atom named by its own string. The first test checks one instance of each clause. A determiner $np/n$ spanning 4 to 5 becomes $\forall x.\ n(5, x) \multimap np(4, x)$, so that its argument must start at 5. A verb $np \backslash s$ spanning 6 to 7 becomes $\forall x.\ np(x, 6) \multimap s(x, 7)$ and takes a noun phrase that ends at 6. A product $n \bullet np$ spanning 4 to 6 becomes $\exists x.\ n(4, x) \otimes np(x, 6)$. The test also checks that a slash of a named mode is refused, and that an instance of `AtomPredicates` with no predicate for $n$ makes `place` and `goal_of` return `Unpredicated`.

The second test instantiates the translation at the language `Skewed`, whose view gives every leftward slash a third direction that is neither the leftward nor the rightward direction of the language. It checks that `place` refuses such a slash as `Untranslatable`, and that a rightward slash is still translated with its argument to the right.

```qvr
family LambekAtom : Type = K.Formula

module LambekPredicates : AtomPredicates
    export family Formula : Type = LambekAtom
    export define predicate(a : K.Formula) : D.Option[String] !{} =
        case a
            K.Atom(name) =>
                return D.Some(name)
            _ =>
                return D.None

module Q = Positions(K.LambekFormulas, LambekPredicates)

define is_formula(r : D.Result[Unplaced[K.Formula], M.Logic.Formula], expected : M.Logic.Formula) : Bool !{} =
    case r
        D.Ok(a) =>
            M.Logic.Formula.eq(a, expected)
        D.Err(_) =>
            return false

define untranslatable(r : D.Result[Unplaced[K.Formula], M.Logic.Formula]) : Bool !{} =
    case r
        D.Err(Untranslatable(_)) =>
            return true
        _ =>
            return false

define endpoints() : Bool * Bool * Bool * Bool !{} =
    let four <- M.constant("4")
    let five <- M.constant("5")
    let six <- M.constant("6")
    let seven <- M.constant("7")
    let x = M.Logic.Term.var(0)
    let np = K.Atom("np")
    let n = K.Atom("n")
    let s = K.Atom("s")
    let n5x <- M.span("n", five, x)
    let np4x <- M.span("np", four, x)
    let npx6 <- M.span("np", x, six)
    let sx7 <- M.span("s", x, seven)
    let n4x <- M.span("n", four, x)
    let det <- Q.place(K.Slash(K.Rightward, K.Plain, np, n), four, five)
    let verb <- Q.place(K.Slash(K.Leftward, K.Plain, s, np), six, seven)
    let pair <- Q.place(K.Times(K.Plain, n, np), four, six)
    let named <- Q.place(K.Slash(K.Rightward, K.Named("m"), np, n), four, five)
    let one <- is_formula(det, M.All(M.Implies(n5x, np4x)))
    let two <- is_formula(verb, M.All(M.Implies(npx6, sx7)))
    let three <- is_formula(pair, M.Exists(M.Tensor(n4x, npx6)))
    let four_ok <- untranslatable(named)
    return (one, two, three, four_ok)

# Only the atom np has a predicate.
module OnlyNp : AtomPredicates
    export family Formula : Type = LambekAtom
    export define predicate(a : K.Formula) : D.Option[String] !{} =
        case a
            K.Atom("np") =>
                return D.Some("np")
            _ =>
                return D.None

module Partial = Positions(K.LambekFormulas, OnlyNp)

define unpredicated_n(r : D.Result[Unplaced[K.Formula], M.Logic.Formula]) : Bool !{} =
    case r
        D.Err(Unpredicated(K.Atom("n"))) =>
            return true
        _ =>
            return false

define unpredicated() : Bool * Bool * Bool !{} =
    let four <- M.constant("4")
    let five <- M.constant("5")
    let np = K.Atom("np")
    let n = K.Atom("n")
    let np45 <- M.span("np", four, five)
    let atom <- Partial.place(np, four, five)
    let det <- Partial.place(K.Slash(K.Rightward, K.Plain, np, n), four, five)
    let goal <- Partial.goal_of(n)
    let one <- is_formula(atom, np45)
    let two <- unpredicated_n(det)
    let three <- unpredicated_n(goal)
    return (one, two, three)

test "Lambek connectives constrain the shared endpoints" =
    expect endpoints() == (true, true, true, true)
    expect unpredicated() == (true, true, true)

# A language of formulas with a third direction: its view gives every leftward slash the
# direction 2, which is neither of the two directions the language names, and the translation
# refuses such a slash rather than reading it as either.
family SkewedDirection : Type = Int

module Skewed : SL.Formulas
    export family Formula : Type = LambekAtom
    export family Mode : Type = K.Mode
    export family Direction : Type = SkewedDirection
    export define same_formula(a : K.Formula, b : K.Formula) : Bool !{} =
        K.LambekFormulas.same_formula(a, b)
    export define same_mode(a : K.Mode, b : K.Mode) : Bool !{} =
        K.LambekFormulas.same_mode(a, b)
    export define same_direction(a : Int, b : Int) : Bool !{} =
        return a == b
    export define plain() : K.Mode !{} =
        K.LambekFormulas.plain()
    export define leftward() : Int !{} =
        return 0
    export define rightward() : Int !{} =
        return 1
    export define canonical(a : K.Formula) : D.Option[K.Formula] !{} =
        return D.Some(a)
    export define view(a : K.Formula) : SL.Shape[K.Formula, K.Mode, Int] !{} =
        let shape <- K.LambekFormulas.view(a)
        case shape
            SL.Residual(d, m, x, y) =>
                let rightward <- K.LambekFormulas.same_direction(d, K.Rightward)
                if rightward then
                    return SL.Residual(1, m, x, y)
                else
                    return SL.Residual(2, m, x, y)
            SL.Atomic =>
                return SL.Atomic
            SL.Unit =>
                return SL.Unit
            SL.Product(m, x, y) =>
                return SL.Product(m, x, y)
            SL.Diamond(m, x) =>
                return SL.Diamond(m, x)
            SL.Box(m, x) =>
                return SL.Box(m, x)
            SL.Meet(x, y) =>
                return SL.Meet(x, y)
            SL.Join(x, y) =>
                return SL.Join(x, y)

module SkewedPositions = Positions(Skewed, LambekPredicates)

define skewed() : Bool * Bool !{} =
    let four <- M.constant("4")
    let five <- M.constant("5")
    let np = K.Atom("np")
    let n = K.Atom("n")
    let left <- SkewedPositions.place(K.Slash(K.Leftward, K.Plain, np, n), four, five)
    let right <- SkewedPositions.place(K.Slash(K.Rightward, K.Plain, np, n), four, five)
    let n5x <- M.span("n", five, M.Logic.Term.var(0))
    let np4x <- M.span("np", four, M.Logic.Term.var(0))
    let refused <- untranslatable(left)
    let placed <- is_formula(right, M.All(M.Implies(n5x, np4x)))
    return (refused, placed)

test "a direction that is neither leftward nor rightward is refused" =
    expect skewed() == (true, true)
```

In the translation of a transitive verb $(np \backslash s)/np$ spanning 1 to 2, the end of the object is bound at the outer binder and the start of the subject at the inner one:

$$
\lVert (np \backslash s)/np\rVert^{1,2} = \forall y.\ np(2, y) \multimap \forall x.\ \bigl(np(x, 1) \multimap s(x, y)\bigr).
$$

The index of the end of the object thus rises by one inside the inner implication, and the test below compares the output of `place` with this formula written in de Bruijn indices.

```qvr
define transitive() : Bool !{} =
    let np = K.Atom("np")
    let v = K.Slash(K.Rightward, K.Plain, K.Slash(K.Leftward, K.Plain, K.Atom("s"), np), np)
    let x = M.Logic.Term.var(0)
    let y = M.Logic.Term.var(1)
    let l <- M.constant("1")
    let r <- M.constant("2")
    let object_np <- M.span("np", r, x)
    let subject_np <- M.span("np", x, l)
    let sxy <- M.span("s", x, y)
    let result = M.All(M.Implies(subject_np, sxy))
    let found <- Q.place(v, l, r)
    is_formula(found, M.All(M.Implies(object_np, result)))

test "the two arguments of a transitive verb have distinct endpoints" =
    expect transitive()
```

## A lexical assignment

In *Kim admires Sandy*, with $np, (np \backslash s)/np, np \vdash s$, the verb spans 1 to 2, and a natural deduction of the translated judgment instantiates the two universals of the verb at the end of the object and the start of the subject. The test below checks that the MILL1 checker accepts this deduction. It also checks two rejections: swapping the hypotheses for *Kim* and *Sandy* in the deduction keeps their categories but breaks the positions the verb requires, and so does the same deduction over the reordered words.

```qvr
define sentence(xs : D.List[K.Formula], p : FO.Proof) : Bool !{} =
    let g <- Q.Calc.sequence(xs)
    let hypotheses <- Q.context_of(g)
    let goal <- Q.goal_of(K.Atom("s"))
    case (hypotheses, goal)
        (D.Ok(hs), D.Ok(c)) =>
            FO.check(hs, p, c, 0)
        _ =>
            return false

define kim_admires_sandy() : Bool * Bool * Bool !{} =
    let np = K.Atom("np")
    let v = K.Slash(K.Rightward, K.Plain, K.Slash(K.Leftward, K.Plain, K.Atom("s"), np), np)
    let last <- Q.right_end()
    let first <- Q.boundary(0)
    let verb = FO.Specialize(FO.Hyp(1), last)
    let subject = FO.Specialize(FO.Apply(verb, FO.Hyp(2)), first)
    let swapped = FO.Specialize(FO.Apply(verb, FO.Hyp(0)), first)
    let order = D.Cons(np, D.Cons(v, D.Cons(np, D.Nil)))
    let reordered = D.Cons(v, D.Cons(np, D.Cons(np, D.Nil)))
    let one <- sentence(order, FO.Apply(subject, FO.Hyp(0)))
    let two <- sentence(order, FO.Apply(swapped, FO.Hyp(2)))
    let three <- sentence(reordered, FO.Apply(subject, FO.Hyp(0)))
    return (one, not two, not three)

test "the position translation distinguishes two occurrences of np" =
    expect kim_admires_sandy() == (true, true, true)
```

## The translation against the laws

The last test instantiates the law checkers of `logic.translation` at $\mathbf{L}$ and at $\mathbf{NL}$. On four sample judgments, three provable in $\mathbf{L}$ and one refuted, the translation preserves the entailments of $\mathbf{L}$.

The translation does not reflect entailment, for two reasons, and the test checks one instance of each. First, the translation forgets the bracketing of the antecedent, so that $a/b \circ b/c \vdash a/c$ is refuted in $\mathbf{NL}$ and has a provable image. Second, MILL1 allows an implication to be proved from no hypotheses. The image of $b/b$ over an empty span is provable for this reason, and so $a/(b/b) \vdash a$, which is refuted in $\mathbf{L}$, has a provable image. The test also checks that the translation refuses an antecedent with a bracket and a formula with the unit.

```qvr
module LEntailment = T.EntailmentLaws(K.Lambek, FO.MILL1, Q.ToMILL1)
module NLEntailment = T.EntailmentLaws(K.NL, FO.MILL1, Q.ToMILL1)

define a() : K.Formula !{} =
    return K.Atom("a")

define b() : K.Formula !{} =
    return K.Atom("b")

define c() : K.Formula !{} =
    return K.Atom("c")

define over(x : K.Formula, y : K.Formula) : K.Formula !{} =
    return K.Slash(K.Rightward, K.Plain, x, y)

define under(y : K.Formula, x : K.Formula) : K.Formula !{} =
    return K.Slash(K.Leftward, K.Plain, x, y)

define judgments() : D.List[Q.Calc.Structure * K.Formula] !{} =
    let x <- a()
    let y <- b()
    let z <- c()
    let f <- over(x, y)
    let g <- over(y, z)
    let h <- under(y, x)
    let fz <- over(x, z)
    let app = Q.Calc.Combine(K.Plain, Q.Calc.Hyp(f), Q.Calc.Hyp(y))
    let left = Q.Calc.Combine(K.Plain, Q.Calc.Hyp(y), Q.Calc.Hyp(h))
    let comp = Q.Calc.Combine(K.Plain, Q.Calc.Hyp(f), Q.Calc.Hyp(g))
    let back = Q.Calc.Combine(K.Plain, Q.Calc.Hyp(y), Q.Calc.Hyp(f))
    return D.Cons((app, x), D.Cons((left, x), D.Cons((comp, fz), D.Cons((back, x), D.Nil))))

define is_holds(found : L.Finding[Q.Calc.Structure * K.Formula]) : Bool !{} =
    L.clean[Q.Calc.Structure * K.Formula](found)

define fails(found : L.Finding[Q.Calc.Structure * K.Formula]) : Bool !{} =
    case found
        L.Fails(_) =>
            return true
        _ =>
            return false

define laws() : Bool * Bool * Bool * Bool !{} =
    let js <- judgments()
    let x <- a()
    let y <- b()
    let z <- c()
    let f <- over(x, y)
    let g <- over(y, z)
    let fz <- over(x, z)
    let bb <- over(y, y)
    let lifted <- over(x, bb)
    let preserved <- LEntailment.preserved(js)
    let comp = (Q.Calc.Combine(K.Plain, Q.Calc.Hyp(f), Q.Calc.Hyp(g)), fz)
    let composed <- NLEntailment.reflected(D.Cons(comp, D.Nil))
    let empty <- LEntailment.reflected(D.Cons((Q.Calc.Hyp(lifted), x), D.Nil))
    let bracketed <- Q.ToMILL1.context(Q.Calc.Bracket(K.Named("island"), Q.Calc.Hyp(x)))
    let one_refused <- Q.ToMILL1.formula(K.One)
    let one <- is_holds(preserved)
    let two <- fails(composed)
    let three <- fails(empty)
    let four <- refusals(bracketed, one_refused)
    return (one, two, three, four)

define refusals(x : D.Result[Unplaced[K.Formula], D.List[M.Logic.Formula]], y : D.Result[Unplaced[K.Formula], M.Logic.Formula]) : Bool !{} =
    case (x, y)
        (D.Err(OutsideStructure), D.Err(Untranslatable(K.One))) =>
            return true
        _ =>
            return false

test "the translation preserves L entailment, reflects neither association nor emptiness, and refuses what it cannot place" =
    expect laws() == (true, true, true, true)
```

## References

- Moot, R., & Piazza, M. (2001). Linguistic applications of first order intuitionistic linear logic. *Journal of Logic, Language and Information*, 10(2), 211–232. [doi:10.1023/A:1008399708659](https://doi.org/10.1023/A:1008399708659)
