---
title: "The Lambek logics over the sequent calculi"
description: "NL and L as logics in the sense of the logic package, over the sequent calculi of substructural_logic.sequents, with powerset residuated groupoid models."
---

This module presents the nonassociative and the associative Lambek calculus as logics in the sense of the [`logic`](https://github.com/quivers-dev/logics/tree/main/packages/logic) package, over the sequent calculi of [`substructural_logic.sequents`](sequents.qvr.md), and interprets them in powerset residuated groupoids. `LambekFormulas` implements `Formulas` for the formulas of [`substructural_logic.calculi`](calculi.qvr.md), which this module re-exports, and `Calc` is the module of sequent calculi over this language.

```qvr
# The logics NL and Lambek of this module read the sequent calculi of substructural_logic.sequents,
# not the deductions of substructural_logic.calculi, whose rules substructural_logic.lambek tests.
# Stating them over the deductions needs a functor applied to a deduction
# (quivers-dev/quivers#628) and, for the readers of their certificates, an interpretation over a
# deduction parameter checked once and instantiated at each application (#631, #632). The module
# imports no deduction, so that its readers (substructural_logic.curry_howard and
# linear_logic.lambek) do not lower the deductions of substructural_logic.lambek.
import std.data as D
import logic as L
import substructural_logic as SL
import substructural_logic.sequents as S
import substructural_logic.algebra as A
export import substructural_logic.calculi (Mode, Plain, Named, Direction, Leftward, Rightward, Formula, Atom, Slash, Times, Diamond, Box, One, Meet, Join)

family LambekFormula : Type = Formula
family LambekMode : Type = Mode
family LambekDirection : Type = Direction

#! The language of Lambek formulas.
export module LambekFormulas : SL.Formulas
    export family Formula : Type = LambekFormula
    export family Mode : Type = LambekMode
    export family Direction : Type = LambekDirection
    export define same_formula(a : LambekFormula, b : LambekFormula) : Bool !{} =
        return a == b
    export define same_mode(a : LambekMode, b : LambekMode) : Bool !{} =
        return a == b
    export define same_direction(a : LambekDirection, b : LambekDirection) : Bool !{} =
        return a == b
    export define plain() : LambekMode !{} =
        return Plain
    export define leftward() : LambekDirection !{} =
        return Leftward
    export define rightward() : LambekDirection !{} =
        return Rightward
    export define canonical(a : LambekFormula) : D.Option[LambekFormula] !{} =
        return D.Some(a)
    export define view(a : LambekFormula) : SL.Shape[LambekFormula, LambekMode, LambekDirection] !{} =
        case a
            Atom(_) =>
                return SL.Atomic
            Slash(d, m, x, y) =>
                return SL.Residual(d, m, x, y)
            Times(m, x, y) =>
                return SL.Product(m, x, y)
            Diamond(m, x) =>
                return SL.Diamond(m, x)
            Box(m, x) =>
                return SL.Box(m, x)
            One =>
                return SL.Unit
            Meet(x, y) =>
                return SL.Meet(x, y)
            Join(x, y) =>
                return SL.Join(x, y)

#! The sequent calculi over Lambek formulas.
export module Calc = S.Sequents(LambekFormulas)

define a() : Formula !{} =
    return Atom("a")

define b() : Formula !{} =
    return Atom("b")

define c() : Formula !{} =
    return Atom("c")
```

## Groupoid models

A groupoid is a set $G$ with a binary operation, written here by juxtaposition. In the powerset model over $G$, each atom denotes a subset of $G$ and the connectives of the plain mode denote as follows.

$$
[\![A / B]\!] = \{z : \forall y \in [\![B]\!].\ z y \in [\![A]\!]\}, \qquad
[\![B \backslash A]\!] = \{z : \forall y \in [\![B]\!].\ y z \in [\![A]\!]\}, \qquad
[\![A \bullet B]\!] = \{x y : x \in [\![A]\!], y \in [\![B]\!]\}
$$

The additives are intersection and union, $[\![A \wedge B]\!] = [\![A]\!] \cap [\![B]\!]$ and $[\![A \vee B]\!] = [\![A]\!] \cup [\![B]\!]$. A plain fork denotes the products of the points of its two sides, and $\Gamma \vdash A$ is satisfied when $[\![\Gamma]\!] \subseteq [\![A]\!]$. Every theorem of $\mathbf{NL}$ with the additives is satisfied in every such model, and every theorem of $\mathbf{L}$ in every model over an associative groupoid. The module does not prove this soundness result. The tests at the end check it for four judgments in three associative groupoids.

A model `Table(n, table, atoms)` gives a size $n$, the operation as a table of $n^2$ entries read row by row (the product $x y$ is entry $x n + y$), and the points of each atom. Evaluation is partial, and `inside(m, a, z)` returns `None` when the formula has no value. A formula has no value in a model of negative size, in a model that does not list one of its atoms, or when evaluating it reads a table entry that is missing or lies outside $\{0, \dots, n - 1\}$, or when it uses a named mode, a modality or the unit, none of which a groupoid interprets. An antecedent with an empty structure, a bracket or a named fork likewise has no value under `inside_structure`.

```qvr
#! A finite groupoid, its table read row by row, and the points of each atom.
export family Groupoid : Type
    constructor Table : Int * D.List[Int] * D.List[String * D.List[Int]] -> Groupoid

define times(m : Groupoid, x : Int, y : Int) : D.Option[Int] !{} =
    let Table(n, table, _) = m
    let found <- D.nth[Int](table, x * n + y)
    case found
        D.Some(z) =>
            if z >= 0 && z < n then
                return D.Some(z)
            else
                return D.None
        D.None =>
            return D.None

# i divided by a positive n, rounded down, by repeated subtraction.
define quotient(i : Int, n : Int) : Int !{} =
    if i < n then
        return 0
    else
        let rest <- quotient(i - n, n)
        return rest + 1

define either(x : D.Option[Bool], y : D.Option[Bool]) : D.Option[Bool] !{} =
    case (x, y)
        (D.Some(a), D.Some(b)) =>
            return D.Some(a || b)
        _ =>
            return D.None

# The points of a formula's denotation in ascending order, or none when it has no value.
family Points : Type = D.Option[D.List[Int]]

# The points of {0, ..., n - 1} that xs lists, in ascending order.
define restrict(n : Int, xs : D.List[Int]) : D.List[Int] !{} =
    let all <- D.range(0, n)
    D.filter[Int](listed, all)
where
    define listed(z : Int) : Bool !{} =
        D.member[Int](D.eq_int, z, xs)

#! The points that a denotes in m, in ascending order, if a has a value.
export define denotation(m : Groupoid, a : Formula) : D.Option[D.List[Int]] !{} =
    let Table(n, _, _) = m
    if n < 0 then
        return D.None
    else
        Formula.fold[Points](atom, residual, product, modal, modal, constant_one, meet, join, a)
where
    define atom(p : String) : Points !{} =
        let Table(n, _, vals) = m
        let found <- D.lookup[String, D.List[Int]](D.eq_string, p, vals)
        case found
            D.Some(xs) =>
                let here <- restrict(n, xs)
                return D.Some(here)
            D.None =>
                return D.None
    define residual(d : Direction, md : Mode, x : Points, y : Points) : Points !{} =
        case (md, x, y)
            (Plain, D.Some(xs), D.Some(ys)) =>
                divided(m, d, xs, ys)
            _ =>
                return D.None
    define product(md : Mode, x : Points, y : Points) : Points !{} =
        case (md, x, y)
            (Plain, D.Some(xs), D.Some(ys)) =>
                multiplied(m, xs, ys)
            _ =>
                return D.None
    define modal(md : Mode, x : Points) : Points !{} =
        return D.None
    define constant_one() : Points !{} =
        return D.None
    define meet(x : Points, y : Points) : Points !{} =
        case (x, y)
            (D.Some(xs), D.Some(_)) =>
                let common <- D.filter[Int](also, xs)
                return D.Some(common)
            _ =>
                return D.None
    where
        define also(z : Int) : Bool !{} =
            case y
                D.Some(ys) =>
                    D.member[Int](D.eq_int, z, ys)
                D.None =>
                    return false
    define join(x : Points, y : Points) : Points !{} =
        case (x, y)
            (D.Some(xs), D.Some(ys)) =>
                let Table(n, _, _) = m
                let both <- D.append[Int](xs, ys)
                let here <- restrict(n, both)
                return D.Some(here)
            _ =>
                return D.None

#! Whether the point z is in the denotation of a, if a has one.
export define inside(m : Groupoid, a : Formula, z : Int) : D.Option[Bool] !{} =
    let found <- denotation(m, a)
    case found
        D.Some(zs) =>
            let here <- D.member[Int](D.eq_int, z, zs)
            return D.Some(here)
        D.None =>
            return D.None

define ordered_times(m : Groupoid, d : Direction, z : Int, i : Int) : D.Option[Int] !{} =
    case d
        Rightward =>
            times(m, z, i)
        Leftward =>
            times(m, i, z)

# The points z whose product with every point of ys, on the side that d names, lies in xs; none
# when one of these products is missing from the table.
define divided(m : Groupoid, d : Direction, xs : D.List[Int], ys : D.List[Int]) : Points !{} =
    let Table(n, _, _) = m
    let all <- D.range(0, n)
    D.List.fold[Int, Points](none_yet, keep, all)
where
    define none_yet() : Points !{} =
        return D.Some(D.Nil)
    define keep(z : Int, rest : Points) : Points !{} =
        let here <- every_product(m, d, xs, ys, z)
        case (here, rest)
            (D.Some(true), D.Some(zs)) =>
                return D.Some(D.Cons(z, zs))
            (D.Some(false), D.Some(zs)) =>
                return D.Some(zs)
            _ =>
                return D.None

# Whether every point i of ys has its product with z, on the side that d names, in xs.
define every_product(m : Groupoid, d : Direction, xs : D.List[Int], ys : D.List[Int], z : Int) : D.Option[Bool] !{} =
    D.List.fold[Int, D.Option[Bool]](vacuous, also, ys)
where
    define vacuous() : D.Option[Bool] !{} =
        return D.Some(true)
    define also(i : Int, rest : D.Option[Bool]) : D.Option[Bool] !{} =
        let w <- ordered_times(m, d, z, i)
        case (w, rest)
            (D.Some(v), D.Some(r)) =>
                let here <- D.member[Int](D.eq_int, v, xs)
                return D.Some(here && r)
            _ =>
                return D.None

# The products p q of a point p of xs and a point q of ys; none when an entry of the table is
# missing.
define multiplied(m : Groupoid, xs : D.List[Int], ys : D.List[Int]) : Points !{} =
    let Table(n, _, _) = m
    let pairs <- D.range(0, n * n)
    let found <- D.List.fold[Int, Points](none_yet, add, pairs)
    case found
        D.Some(ws) =>
            let here <- restrict(n, ws)
            return D.Some(here)
        D.None =>
            return D.None
where
    define none_yet() : Points !{} =
        return D.Some(D.Nil)
    define add(i : Int, rest : Points) : Points !{} =
        let Table(n, _, _) = m
        let p <- quotient(i, n)
        let q = i % n
        let hit <- times(m, p, q)
        let left <- D.member[Int](D.eq_int, p, xs)
        let right <- D.member[Int](D.eq_int, q, ys)
        case (hit, rest)
            (D.Some(w), D.Some(ws)) =>
                if left && right then
                    return D.Some(D.Cons(w, ws))
                else
                    return D.Some(ws)
            _ =>
                return D.None

#! Whether the point z is in the denotation of an antecedent, if it has one.
export define inside_structure(m : Groupoid, x : Calc.Structure, z : Int) : D.Option[Bool] !{} =
    let Table(n, _, _) = m
    case x
        _ if n < 0 =>
            return D.None
        Calc.Hyp(a) =>
            inside(m, a, z)
        Calc.Combine(Plain, l, r) =>
            split(m, l, r, z, 0, n)
        _ =>
            return D.None
where
    define split(g : Groupoid, l : Calc.Structure, r : Calc.Structure, w : Int, i : Int, size : Int) : D.Option[Bool] !{} =
        if i >= size * size then
            return D.Some(false)
        else
            let p <- quotient(i, size)
            let q = i % size
            let hit <- times(g, p, q)
            let left <- inside_structure(g, l, p)
            let right <- inside_structure(g, r, q)
            let rest <- split(g, l, r, w, i + 1, size)
            case (hit, left, right)
                (D.Some(v), D.Some(a), D.Some(b)) =>
                    either(D.Some(v == w && a && b), rest)
                _ =>
                    return D.None

define included(m : Groupoid, x : Calc.Structure, a : Formula, z : Int, n : Int, violated : Bool) : L.Status !{} =
    if z >= n then
        if violated then
            return L.Unsatisfied
        else
            return L.Satisfied
    else
        let premise <- inside_structure(m, x, z)
        let conclusion <- inside(m, a, z)
        case (premise, conclusion)
            (D.Some(p), D.Some(c)) =>
                included(m, x, a, z + 1, n, violated || (p && (not c)))
            _ =>
                return L.NoValue
```

## The logics

`Logic(K)` presents the calculus `K.calculus()` as a logic in the sense of the `logic` package. Its contexts are antecedents, its verdict is the result of `Calc.prove`, and its proofs are certificates, which `Calc.check` checks. A verdict holds when search proves the sequent and is refuted when search exhausts the alternatives. Neither is the case for an ill-formed sequent or for one on which search exhausted its contraction budget, which is zero here. A weakening adds a hypothesis in the plain mode, and `value` and `satisfies` evaluate in a groupoid.

The block below defines the functor and applies it twice. `NL` is the nonassociative Lambek calculus and `Lambek` is the associative one, $\mathbf{L}$.

```qvr
#! A calculus over Lambek formulas.
export signature Calculus
    define calculus() : Calc.Calculus !{}

#! A calculus as a logic, with groupoid models.
export module Logic(K : Calculus)
    export family Formula : Type = LambekFormula
    export family Context : Type = Calc.Structure
    export family Verdict : Type = Calc.Result
    export family Proof : Type = Calc.Proof
    export family Model : Type = Groupoid
    export family Value : Type = D.Option[D.List[Int]]

    export define same_formula(a : LambekFormula, b : LambekFormula) : Bool !{} =
        return a == b

    export define entails(premises : Calc.Structure, conclusion : LambekFormula) : Calc.Result !{} =
        let calc <- K.calculus()
        Calc.prove(calc, Calc.Entails(premises, conclusion))

    export define holds(v : Calc.Result) : Bool !{} =
        case v
            Calc.Proved(_) =>
                return true
            _ =>
                return false

    export define refuted(v : Calc.Result) : Bool !{} =
        case v
            Calc.Refuted =>
                return true
            _ =>
                return false

    export define witness(v : Calc.Result) : D.Option[Calc.Proof] !{} =
        case v
            Calc.Proved(p) =>
                return D.Some(p)
            _ =>
                return D.None

    export define check(premises : Calc.Structure, proof : Calc.Proof, conclusion : LambekFormula) : Bool !{} =
        let calc <- K.calculus()
        Calc.check(calc, Calc.Entails(premises, conclusion), proof)

    export define single(a : LambekFormula) : Calc.Structure !{} =
        return Calc.Hyp(a)

    export define weakenings(g : Calc.Structure, a : LambekFormula) : D.List[Calc.Structure] !{} =
        Calc.weakenings(Plain, g, a)

    export define cuts(outer : Calc.Structure, a : LambekFormula, inner : Calc.Structure) : D.List[Calc.Structure] !{} =
        Calc.cuts(outer, a, inner)

    export define value(m : Groupoid, a : LambekFormula) : D.Option[D.List[Int]] !{} =
        let Table(n, _, _) = m
        if n < 0 then
            return D.None
        else
            denotation(m, a)

    export define satisfies(m : Groupoid, premises : Calc.Structure, conclusion : LambekFormula) : L.Status !{} =
        let Table(n, _, _) = m
        if n < 0 then
            return L.NoValue
        else
            included(m, premises, conclusion, 0, n, false)

module NLCalculus : Calculus
    export define calculus() : Calc.Calculus !{} =
        return Calc.NL

module LCalculus : Calculus
    export define calculus() : Calc.Calculus !{} =
        Calc.associative()

#! The nonassociative Lambek calculus.
export module NL = Logic(NLCalculus)

#! The associative Lambek calculus.
export module Lambek = Logic(LCalculus)
```

## The logics against the laws and the models

The last tests instantiate the law checkers of `logic` at the two logics. A clean report from a checker covers the instances listed in the test and no others.

On four sample formulas $\mathbf{NL}$ and $\mathbf{L}$ are reflexive. $\mathbf{NL}$ is not monotone, since $a \vdash a$ holds and its weakening by $b$ is refuted, and it admits the one sampled cut, of $b \vdash (a/b) \backslash a$ into $a/b \circ (a/b) \backslash a \vdash a$. On four judgments, search in each logic agrees with the checker, and what it proves is satisfied in the three sample groupoids. The groupoid $\{0, 1, 2\}$ with $x y = y$ refutes the weakening $a \circ b \vdash a$. A judgment with a modality, an unlisted atom, a table that is too short or a bracket has no value, and neither does any formula, structure or judgment in a table of size $-1$. No verdict of $\mathbf{NL}$ on the four judgments both holds and is refuted.

One test of the block concerns the exported traversals of `sequents` and not the models. `positions` lists each subtree of a structure with the frame around it, root first; `weakenings` adds a hypothesis at each position on either side; and `cuts` replaces each occurrence of a formula, erasing the occurrence when the replacement is empty. The test compares each result with the full expected list.

```qvr
module NLLaws = L.Laws(NL, NL)
module LLaws = L.Laws(Lambek, Lambek)
module NLSearch = L.SearchLaws(NL)
module LSearch = L.SearchLaws(Lambek)
module NLVerdicts = L.VerdictLaws(NL)

define samples() : D.List[Formula] !{} =
    let x <- a()
    let y <- b()
    let f = Slash(Rightward, Plain, x, y)
    let g = Slash(Leftward, Plain, x, y)
    return D.Cons(x, D.Cons(f, D.Cons(g, D.Cons(Times(Plain, x, y), D.Nil))))

define judgments() : D.List[Calc.Structure * Formula] !{} =
    let x <- a()
    let y <- b()
    let z <- c()
    let f = Slash(Rightward, Plain, x, y)
    let g = Slash(Rightward, Plain, y, z)
    let app = Calc.Combine(Plain, Calc.Hyp(f), Calc.Hyp(y))
    let comp = Calc.Combine(Plain, Calc.Hyp(f), Calc.Hyp(g))
    let fz = Slash(Rightward, Plain, x, z)
    let lift = Slash(Leftward, Plain, x, f)
    return D.Cons((app, x), D.Cons((comp, fz), D.Cons((Calc.Hyp(y), lift), D.Cons((app, y), D.Nil))))

define clean_judgments(found : L.Finding[Calc.Structure * Formula]) : Bool !{} =
    L.clean[Calc.Structure * Formula](found)

define failed(found : L.Finding[Calc.Structure * Formula]) : Bool !{} =
    case found
        L.Fails(_) =>
            return true
        _ =>
            return false

define laws() : Bool * Bool * Bool * Bool !{} =
    let xs <- samples()
    let reflexive <- NLLaws.reflexivity(xs)
    let r <- L.clean[Formula](reflexive)
    let x <- a()
    let y <- b()
    let monotone <- NLLaws.monotonicity(D.Cons((Calc.Hyp(x), x), D.Nil), D.Cons(y, D.Nil))
    let m <- failed(monotone)
    let f = Slash(Rightward, Plain, x, y)
    let lifted = Slash(Leftward, Plain, x, f)
    let cut = D.Cons((Calc.Hyp(y), lifted, Calc.Combine(Plain, Calc.Hyp(f), Calc.Hyp(lifted)), x), D.Nil)
    let transitive <- NLLaws.transitivity(cut)
    let t <- clean_judgments(transitive)
    let l_reflexive <- LLaws.reflexivity(xs)
    let lr <- L.clean[Formula](l_reflexive)
    return (r, m, t, lr)

# The groupoid {0, 1} with x y = 1 for all x, y; a = {1}, b = {0, 1}, c = {0}.
define flat() : Groupoid !{} =
    return Table(2, D.Cons(1, D.Cons(1, D.Cons(1, D.Cons(1, D.Nil)))), D.Cons(("a", D.Cons(1, D.Nil)), D.Cons(("b", D.Cons(0, D.Cons(1, D.Nil))), D.Cons(("c", D.Cons(0, D.Nil)), D.Nil))))

# The groupoid {0, 1, 2} with x y = x; a = {0}, b = {1, 2}, c = {2}.
define left_zero() : Groupoid !{} =
    return Table(3, D.Cons(0, D.Cons(0, D.Cons(0, D.Cons(1, D.Cons(1, D.Cons(1, D.Cons(2, D.Cons(2, D.Cons(2, D.Nil))))))))), D.Cons(("a", D.Cons(0, D.Nil)), D.Cons(("b", D.Cons(1, D.Cons(2, D.Nil))), D.Cons(("c", D.Cons(2, D.Nil)), D.Nil))))

# The groupoid {0, 1, 2} with x y = y; a = {0}, b = {1, 2}, c = {2}.
define right_zero() : Groupoid !{} =
    return Table(3, D.Cons(0, D.Cons(1, D.Cons(2, D.Cons(0, D.Cons(1, D.Cons(2, D.Cons(0, D.Cons(1, D.Cons(2, D.Nil))))))))), D.Cons(("a", D.Cons(0, D.Nil)), D.Cons(("b", D.Cons(1, D.Cons(2, D.Nil))), D.Cons(("c", D.Cons(2, D.Nil)), D.Nil))))

define models() : D.List[Groupoid] !{} =
    let m <- flat()
    let n <- left_zero()
    let k <- right_zero()
    return D.Cons(m, D.Cons(n, D.Cons(k, D.Nil)))

define search_and_models() : Bool * Bool * Bool * Bool !{} =
    let js <- judgments()
    let ms <- models()
    let agree <- NLSearch.agreement(js)
    let l_agree <- LSearch.agreement(js)
    let sound <- NLSearch.soundness(js, ms)
    let l_sound <- LSearch.soundness(js, ms)
    let one <- clean_judgments(agree)
    let two <- clean_judgments(l_agree)
    let three <- clean_judgments(sound)
    let four <- clean_judgments(l_sound)
    return (one, two, three, four)

define weakening_countermodel() : Bool !{} =
    let m <- right_zero()
    let x <- a()
    let y <- b()
    let status <- NL.satisfies(m, Calc.Combine(Plain, Calc.Hyp(x), Calc.Hyp(y)), x)
    return status == L.Unsatisfied

define no_value() : Bool * Bool * Bool * Bool !{} =
    let m <- flat()
    let x <- a()
    let short = Table(2, D.Cons(1, D.Nil), D.Cons(("a", D.Cons(1, D.Nil)), D.Nil))
    let modal <- NL.satisfies(m, Calc.Hyp(Diamond(Named("island"), x)), x)
    let unlisted <- NL.satisfies(m, Calc.Hyp(Atom("d")), x)
    let malformed <- NL.satisfies(short, Calc.Combine(Plain, Calc.Hyp(x), Calc.Hyp(x)), x)
    let bracketed <- NL.satisfies(m, Calc.Bracket(Named("island"), Calc.Hyp(x)), x)
    return (modal == L.NoValue, unlisted == L.NoValue, malformed == L.NoValue, bracketed == L.NoValue)

define verdicts_exclusive() : Bool !{} =
    let js <- judgments()
    let vs <- collect(js)
    let found <- NLVerdicts.exclusive(vs)
    L.clean[Calc.Result](found)
where
    define collect(rest : D.List[Calc.Structure * Formula]) : D.List[Calc.Result] !{} =
        case rest
            D.Nil =>
                return D.Nil
            D.Cons((g, goal), more) =>
                let v <- NL.entails(g, goal)
                let tail <- collect(more)
                return D.Cons(v, tail)

test "NL is reflexive and transitive on its samples and not monotone" =
    expect laws() == (true, true, true, true)

test "search agrees with the checker and is sound in the sample groupoids" =
    expect search_and_models() == (true, true, true, true)

test "a groupoid refutes weakening" =
    expect weakening_countermodel()

test "a judgment the groupoid does not interpret has no value" =
    expect no_value() == (true, true, true, true)

define negative_size() : Bool * Bool * Bool * Bool !{} =
    let x <- a()
    let m = Table(-1, D.Nil, D.Cons(("a", D.Cons(0, D.Nil)), D.Nil))
    let one <- inside(m, Times(Plain, x, x), 0)
    let two <- inside_structure(m, Calc.Combine(Plain, Calc.Hyp(x), Calc.Hyp(x)), 0)
    let three <- NL.value(m, x)
    let four <- NL.satisfies(m, Calc.Hyp(x), x)
    let first <- no_truth(one)
    let second <- no_truth(two)
    let third <- no_points(three)
    return (first, second, third, four == L.NoValue)

define no_truth(found : D.Option[Bool]) : Bool !{} =
    case found
        D.None =>
            return true
        D.Some(_) =>
            return false

define no_points(found : D.Option[D.List[Int]]) : Bool !{} =
    case found
        D.None =>
            return true
        D.Some(_) =>
            return false

test "a model of negative size gives no value" =
    expect negative_size() == (true, true, true, true)

# The points of a subset of {l, r}, with l the point 0 and r the point 1.
define region_points(x : A.Region) : D.List[Int] !{} =
    case x
        A.Empty =>
            return D.Nil
        A.Left =>
            return D.Cons(0, D.Nil)
        A.Right =>
            return D.Cons(1, D.Nil)
        A.Full =>
            return D.Cons(0, D.Cons(1, D.Nil))

# Whether a denotation is the subset x.
define denotes_region(found : D.Option[D.List[Int]], x : A.Region) : Bool !{} =
    let expected <- region_points(x)
    case found
        D.Some(zs) =>
            D.List.eq[Int](D.eq_int, zs, expected)
        D.None =>
            return false

# In the groupoid {l, r} with x y = x, where a denotes x and b denotes y, each plain connective
# denotes the operation of the model Projection of algebra at x and y.
define projection_agrees(x : A.Region, y : A.Region) : Bool * Bool * Bool * Bool * Bool !{} =
    let u <- a()
    let v <- b()
    let xs <- region_points(x)
    let ys <- region_points(y)
    let m = Table(2, D.Cons(0, D.Cons(0, D.Cons(1, D.Cons(1, D.Nil)))), D.Cons(("a", xs), D.Cons(("b", ys), D.Nil)))
    let over <- denotation(m, Slash(Rightward, Plain, u, v))
    let under <- denotation(m, Slash(Leftward, Plain, u, v))
    let product <- denotation(m, Times(Plain, u, v))
    let meet <- denotation(m, Meet(u, v))
    let swapped <- denotation(m, Times(Plain, v, u))
    let quotient_right <- A.right_division(x, y)
    let quotient_left <- A.left_division(y, x)
    let joined <- A.project(x, y)
    let common <- A.intersect(x, y)
    let reversed <- A.project(y, x)
    let one <- denotes_region(over, quotient_right)
    let two <- denotes_region(under, quotient_left)
    let three <- denotes_region(product, joined)
    let four <- denotes_region(meet, common)
    let five <- denotes_region(swapped, reversed)
    return (one, two, three, four, five)

property "the powerset of the left projection groupoid is the model Projection of the residuated theory" forall (x : A.Region, y : A.Region) =
    expect projection_agrees(x, y) == (true, true, true, true, true)

define same_structures(xs : D.List[Calc.Structure], ys : D.List[Calc.Structure]) : Bool !{} =
    case (xs, ys)
        (D.Nil, D.Nil) =>
            return true
        (D.Cons(x, more), D.Cons(y, rest)) =>
            let same <- Calc.structure_eq(x, y)
            if same then
                same_structures(more, rest)
            else
                return false
        _ =>
            return false

define filled(found : D.List[Calc.Frame * Calc.Structure], marker : Calc.Structure) : D.List[Calc.Structure] !{} =
    case found
        D.Nil =>
            return D.Nil
        D.Cons((frame, _), rest) =>
            let here <- Calc.plug(frame, marker)
            let more <- filled(rest, marker)
            return D.Cons(here, more)

define subtrees(found : D.List[Calc.Frame * Calc.Structure]) : D.List[Calc.Structure] !{} =
    case found
        D.Nil =>
            return D.Nil
        D.Cons((_, y), rest) =>
            let more <- subtrees(rest)
            return D.Cons(y, more)

# The positions of a ∘ ⟨b⟩ are the root, a, ⟨b⟩ and b, in that order.
define located() : Bool * Bool !{} =
    let x <- a()
    let y <- b()
    let z <- c()
    let m = Named("island")
    let p = Calc.Hyp(x)
    let marker = Calc.Hyp(z)
    let boxed = Calc.Bracket(m, Calc.Hyp(y))
    let whole = Calc.Combine(Plain, p, boxed)
    let found <- Calc.positions(whole, Calc.Here)
    let holes <- filled(found, marker)
    let parts <- subtrees(found)
    let expected_holes = D.Cons(marker, D.Cons(Calc.Combine(Plain, marker, boxed), D.Cons(Calc.Combine(Plain, p, marker), D.Cons(Calc.Combine(Plain, p, Calc.Bracket(m, marker)), D.Nil))))
    let expected_parts = D.Cons(whole, D.Cons(p, D.Cons(boxed, D.Cons(Calc.Hyp(y), D.Nil))))
    let one <- same_structures(holes, expected_holes)
    let two <- same_structures(parts, expected_parts)
    return (one, two)

# Weakening a ∘ a by b at each of its three positions, on either side; cutting
# c ∘ c for each a in a ∘ (b ∘ a), and the empty structure for a in a ∘ b.
define weakened_and_cut() : Bool * Bool !{} =
    let x <- a()
    let y <- b()
    let z <- c()
    let p = Calc.Hyp(x)
    let q = Calc.Hyp(y)
    let r = Calc.Hyp(z)
    let pp = Calc.Combine(Plain, p, p)
    let added <- Calc.weakenings(Plain, pp, y)
    let expected_added = D.Cons(Calc.Combine(Plain, q, pp), D.Cons(Calc.Combine(Plain, pp, q), D.Cons(Calc.Combine(Plain, Calc.Combine(Plain, q, p), p), D.Cons(Calc.Combine(Plain, Calc.Combine(Plain, p, q), p), D.Cons(Calc.Combine(Plain, p, Calc.Combine(Plain, q, p)), D.Cons(Calc.Combine(Plain, p, Calc.Combine(Plain, p, q)), D.Nil))))))
    let rr = Calc.Combine(Plain, r, r)
    let outer = Calc.Combine(Plain, p, Calc.Combine(Plain, q, p))
    let cut <- Calc.cuts(outer, x, rr)
    let expected_cut = D.Cons(Calc.Combine(Plain, rr, Calc.Combine(Plain, q, p)), D.Cons(Calc.Combine(Plain, p, Calc.Combine(Plain, q, rr)), D.Nil))
    let emptied <- Calc.cuts(Calc.Combine(Plain, p, q), x, Calc.Empty)
    let one <- same_structures(added, expected_added)
    let two <- same_structures(cut, expected_cut)
    let three <- same_structures(emptied, D.Cons(q, D.Nil))
    return (one, two && three)

test "positions, weakenings and cuts visit every subtree, root first" =
    expect located() == (true, true)
    expect weakened_and_cut() == (true, true)

test "no verdict both holds and is refuted" =
    expect verdicts_exclusive()
```
