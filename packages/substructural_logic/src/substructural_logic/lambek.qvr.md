---
title: "Lambek calculi"
description: "NL and L over formulas with named modes, modalities, and additives, interpreted in powerset residuated groupoid models."
---

The sequences of categories that derive a sentence differ according to whether order and bracketing both matter or only order does. This module gives a language of formulas with every connective of [`substructural_logic`](../substructural_logic.qvr.md), in any number of named modes, and the logics $\mathbf{NL}$ and $\mathbf{L}$ over it. Its models are the powerset residuated groupoids surveyed by [Došen (1992)](https://doi.org/10.1002/malq.19920380113), in which a formula denotes a set of points of a groupoid.

Most of the module is tests. They run the [sequent calculi](sequents.qvr.md) on contrasting pairs of sequents, check certificates that search returns and certificates written by hand, and check the two logics against the laws and models of the [`logic`](https://github.com/quivers-dev/logics/tree/main/packages/logic) package on small samples.

## Formulas

The formulas are those of the following grammar, in which a mode $m$ is either plain or named by a string.

$$
A, B ::= p \mid A /_m B \mid B \backslash_m A \mid A \bullet_m B \mid \Diamond_m A \mid \Box^{\downarrow}_m A \mid
\mathbf{1} \mid A \wedge B \mid A \vee B
$$

The formulas are defined in [`substructural_logic.calculi`](calculi.qvr.md), which this module re-exports. `Slash(d, m, a, b)` is $a /_m b$ when $d$ is `Rightward` and $b \backslash_m a$ when $d$ is `Leftward`. The result comes first and the argument second, as in the view. `LambekFormulas` implements `Formulas` with the derived structural equalities, so that two formulas are the same exactly when they are built alike, and its `canonical` accepts every formula unchanged. `Calc` is the module of sequent calculi over this language.

```qvr
import std.data as D
import logic as L
import substructural_logic as SL
import substructural_logic.sequents as S
import substructural_logic.algebra as A
import std.semiring
export import substructural_logic.calculi (Mode, Plain, Named, Direction, Leftward, Rightward, Formula, Atom, Slash, Times, Diamond, Box, One, Meet, Join)
import substructural_logic.calculi as Calculi

object Domain : FinSet 1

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

define points(vals : D.List[String * D.List[Int]], name : String) : D.Option[D.List[Int]] !{} =
    case vals
        D.Nil =>
            return D.None
        D.Cons((p, xs), rest) =>
            if p == name then
                return D.Some(xs)
            else
                points(rest, name)

# i divided by a positive n, rounded down, by repeated subtraction.
define quotient(i : Int, n : Int) : Int !{} =
    if i < n then
        return 0
    else
        let rest <- quotient(i - n, n)
        return rest + 1

define both(x : D.Option[Bool], y : D.Option[Bool]) : D.Option[Bool] !{} =
    case (x, y)
        (D.Some(a), D.Some(b)) =>
            return D.Some(a && b)
        _ =>
            return D.None

define either(x : D.Option[Bool], y : D.Option[Bool]) : D.Option[Bool] !{} =
    case (x, y)
        (D.Some(a), D.Some(b)) =>
            return D.Some(a || b)
        _ =>
            return D.None

#! Whether the point z is in the denotation of a, if a has one.
export define inside(m : Groupoid, a : Formula, z : Int) : D.Option[Bool] !{} =
    let Table(n, _, vals) = m
    if n < 0 then
        return D.None
    else
        denotes(m, n, vals, a, z)

define denotes(m : Groupoid, n : Int, vals : D.List[String * D.List[Int]], a : Formula, z : Int) : D.Option[Bool] !{} =
    case a
        Atom(p) =>
            let found <- points(vals, p)
            case found
                D.Some(xs) =>
                    let here <- D.member[Int](D.eq_int, z, xs)
                    return D.Some(here)
                D.None =>
                    return D.None
        Slash(d, Plain, x, y) =>
            every_argument(m, d, x, y, z, 0, n)
        Times(Plain, x, y) =>
            some_split(m, x, y, z, 0, n)
        Meet(x, y) =>
            let l <- inside(m, x, z)
            let r <- inside(m, y, z)
            both(l, r)
        Join(x, y) =>
            let l <- inside(m, x, z)
            let r <- inside(m, y, z)
            either(l, r)
        _ =>
            return D.None

# Every argument point i in y has its product with z, on the side the
# direction gives, in x.
define every_argument(m : Groupoid, d : Direction, x : Formula, y : Formula, z : Int, i : Int, n : Int) : D.Option[Bool] !{} =
    if i >= n then
        return D.Some(true)
    else
        let argument <- inside(m, y, i)
        let product <- ordered_times(m, d, z, i)
        case (argument, product)
            (D.Some(false), _) =>
                every_argument(m, d, x, y, z, i + 1, n)
            (D.Some(true), D.Some(w)) =>
                let result <- inside(m, x, w)
                case result
                    D.Some(true) =>
                        every_argument(m, d, x, y, z, i + 1, n)
                    D.Some(false) =>
                        let rest <- every_argument(m, d, x, y, z, i + 1, n)
                        both(D.Some(false), rest)
                    D.None =>
                        return D.None
            _ =>
                return D.None

define ordered_times(m : Groupoid, d : Direction, z : Int, i : Int) : D.Option[Int] !{} =
    case d
        Rightward =>
            times(m, z, i)
        Leftward =>
            times(m, i, z)

# Some pair (p, q) with p q = z has p in x and q in y; pairs are numbered
# i = p n + q.
define some_split(m : Groupoid, x : Formula, y : Formula, z : Int, i : Int, n : Int) : D.Option[Bool] !{} =
    if i >= n * n then
        return D.Some(false)
    else
        let p <- quotient(i, n)
        let q = i % n
        let hit <- times(m, p, q)
        let left <- inside(m, x, p)
        let right <- inside(m, y, q)
        let rest <- some_split(m, x, y, z, i + 1, n)
        case (hit, left, right)
            (D.Some(w), D.Some(a), D.Some(b)) =>
                either(D.Some(w == z && a && b), rest)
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

define all_points(m : Groupoid, a : Formula, z : Int, n : Int) : D.Option[D.List[Int]] !{} =
    if z >= n then
        return D.Some(D.Nil)
    else
        let here <- inside(m, a, z)
        let rest <- all_points(m, a, z + 1, n)
        case (here, rest)
            (D.Some(true), D.Some(more)) =>
                return D.Some(D.Cons(z, more))
            (D.Some(false), D.Some(more)) =>
                return D.Some(more)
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
            all_points(m, a, 0, n)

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

## Conformance

Each test in this section states a contrast between a sequent that holds and one that does not, where the two differ in a premise, an order, a modality or a structural permission. Each calculus of a test is a deduction of [`substructural_logic.calculi`](calculi.qvr.md) or one declared below from its signatures, with its modes as facts and its structural equations through views. The helpers below fix what the tests mean by each outcome through `verdict`. `proved` requires a certificate from search that the deduction's checker accepts, and so each use of it also tests search against the checker. `refuted` requires that the closure contain no proof, and `invalid` that the sequent be outside the calculus.

```qvr
define a() : Formula !{} =
    return Atom("a")

define b() : Formula !{} =
    return Atom("b")

define c() : Formula !{} =
    return Atom("c")

define proved(module K : Deduction[W = std.semiring.Boolean] extends Calculi.Core, g : K.Item, goal : Formula) : Bool !{} =
    let v <- Calculi.verdict(K, g, goal)
    return v == Calculi.Proved

define refuted(module K : Deduction[W = std.semiring.Boolean] extends Calculi.Core, g : K.Item, goal : Formula) : Bool !{} =
    let v <- Calculi.verdict(K, g, goal)
    return v == Calculi.Refuted

define invalid(module K : Deduction[W = std.semiring.Boolean] extends Calculi.Core, g : K.Item, goal : Formula) : Bool !{} =
    let v <- Calculi.verdict(K, g, goal)
    return v == Calculi.Invalid
```

An atomic identity $a \vdash a$ is an instance of the axiom alone. The test below checks that the certificate search returns for it ends in the axiom and that the checker accepts it.

```qvr
define closed_at_once() : Bool !{} =
    let x <- a()
    let g = Calculi.NL.hyp(x)
    let facts = Calculi.NL.weighted_cons(Calculi.NL.need(g, x), true, Calculi.NL.weighted_nil)
    let r <- Calculi.NL.Certificate.search(facts, Calculi.NL.done(g, x), 100, 10000)
    case r
        Calculi.NL.WitnessResult.Proved(proof) =>
            let replayed <- Calculi.NL.Certificate.check(facts, Calculi.NL.done(g, x), proof)
            case (proof, replayed)
                (Calculi.NL.Certificate.rule.axiom(_, _, _), Calculi.NL.WitnessResult.Valid) =>
                    return true
                _ =>
                    return false
        _ =>
            return false

test "the initial sequent is an instance of the axiom" =
    expect closed_at_once()
```

Application $a/b \circ b \vdash a$ requires $b$ on the right of $a/b$, and it fails when the constituents are reversed or the argument is replaced by $a$. Both liftings $a \vdash b/(a \backslash b)$ and $a \vdash (b/a) \backslash b$ hold in $\mathbf{NL}$, since they need a hypothetical argument and no association, while $a \vdash b/(b/a)$ is refuted. Composition $a/b \circ b/c \vdash a/c$ is refuted in $\mathbf{NL}$ and holds in $\mathbf{L}$, though only in that order. The three tests below check these eleven verdicts.

```qvr
define application() : Bool * Bool * Bool * Bool * Bool !{} =
    let x <- a()
    let y <- b()
    let f = Slash(Rightward, Plain, x, y)
    let g = Slash(Leftward, Plain, x, y)
    let one <- proved(Calculi.NL, Calculi.NL.node(Plain, Calculi.NL.hyp(f), Calculi.NL.hyp(y)), x)
    let two <- proved(Calculi.NL, Calculi.NL.node(Plain, Calculi.NL.hyp(y), Calculi.NL.hyp(g)), x)
    let three <- refuted(Calculi.NL, Calculi.NL.node(Plain, Calculi.NL.hyp(y), Calculi.NL.hyp(f)), x)
    let four <- refuted(Calculi.NL, Calculi.NL.node(Plain, Calculi.NL.hyp(g), Calculi.NL.hyp(y)), x)
    let five <- refuted(Calculi.NL, Calculi.NL.node(Plain, Calculi.NL.hyp(f), Calculi.NL.hyp(x)), x)
    return (one, two, three, four, five)

define liftings() : Bool * Bool * Bool !{} =
    let x <- a()
    let y <- b()
    let one <- proved(Calculi.NL, Calculi.NL.hyp(x), Slash(Rightward, Plain, y, Slash(Leftward, Plain, y, x)))
    let two <- proved(Calculi.NL, Calculi.NL.hyp(x), Slash(Leftward, Plain, y, Slash(Rightward, Plain, y, x)))
    let three <- refuted(Calculi.NL, Calculi.NL.hyp(x), Slash(Rightward, Plain, y, Slash(Rightward, Plain, y, x)))
    return (one, two, three)

define composition() : Bool * Bool * Bool !{} =
    let x <- a()
    let y <- b()
    let z <- c()
    let f = Slash(Rightward, Plain, x, y)
    let g = Slash(Rightward, Plain, y, z)
    let goal = Slash(Rightward, Plain, x, z)
    let one <- refuted(Calculi.NL, Calculi.NL.node(Plain, Calculi.NL.hyp(f), Calculi.NL.hyp(g)), goal)
    let two <- proved(Calculi.L, Calculi.L.node(Plain, Calculi.L.hyp(f), Calculi.L.hyp(g)), goal)
    let three <- refuted(Calculi.L, Calculi.L.node(Plain, Calculi.L.hyp(g), Calculi.L.hyp(f)), goal)
    return (one, two, three)

test "application checks direction and consumes exactly one argument" =
    expect application() == (true, true, true, true, true)

test "both type liftings require hypothetical reasoning even in NL" =
    expect liftings() == (true, true, true)

test "association licenses harmonic composition without changing order" =
    expect composition() == (true, true, true)
```

The product separates association from exchange. $(a \bullet b) \bullet c \vdash a \bullet (b \bullet c)$ holds with association and is refuted both in $\mathbf{NL}$ and with exchange alone, and $a \bullet b \vdash b \bullet a$ holds with exchange and is refuted with association alone. In a product-free calculus, `L` without the signature `Products`, a sequent that contains a product is invalid.

```qvr
#! L without the product.
deduction ProductFreeL[W = std.semiring.Boolean] : Domain -> Domain
    extends Calculi.Core, Calculi.associative_plain

define products() : Bool * Bool * Bool * Bool * Bool * Bool !{} =
    let x <- a()
    let y <- b()
    let z <- c()
    let ab = Times(Plain, x, y)
    let left = Times(Plain, ab, z)
    let right = Times(Plain, x, Times(Plain, y, z))
    let swapped = Times(Plain, y, x)
    let one <- refuted(Calculi.NL, Calculi.NL.hyp(left), right)
    let two <- proved(Calculi.L, Calculi.L.hyp(left), right)
    let three <- refuted(Calculi.L, Calculi.L.hyp(ab), swapped)
    let four <- proved(Calculi.NLP, Calculi.NLP.hyp(ab), swapped)
    let five <- refuted(Calculi.NLP, Calculi.NLP.hyp(left), right)
    let six <- invalid(ProductFreeL, ProductFreeL.hyp(ab), ab)
    return (one, two, three, four, five, six)

test "product respects association and permutation independently" =
    expect products() == (true, true, true, true, true, true)
```

A word of category $(a \backslash a) \backslash b$ yields $b$ only if $a \backslash a$ follows from the empty antecedent. The signature `Empty` admits the empty antecedent, and `Unit` also makes the unit a formula. The tests below check that $\vdash a \backslash a$ is invalid in $\mathbf{L}$ and proved with `Empty`, that $\vdash \mathbf{1}$ is invalid with `Empty` alone and proved with `Unit`, and that $a \vdash \mathbf{1}$ stays refuted with the unit.

```qvr
#! L with the empty antecedent.
deduction EmptyL[W = std.semiring.Boolean] : Domain -> Domain
    extends Calculi.Core, Calculi.Products, Calculi.Empty, Calculi.associative_plain

#! L with the empty antecedent and the unit.
deduction UnitL[W = std.semiring.Boolean] : Domain -> Domain
    extends Calculi.Core, Calculi.Products, Calculi.Unit, Calculi.associative_plain

define empty_antecedents() : Bool * Bool * Bool * Bool * Bool !{} =
    let x <- a()
    let y <- b()
    let identity = Slash(Leftward, Plain, x, x)
    let nested = Slash(Leftward, Plain, y, identity)
    let one <- invalid(Calculi.L, Calculi.L.empty, identity)
    let two <- proved(EmptyL, EmptyL.empty, identity)
    let three <- refuted(Calculi.L, Calculi.L.hyp(nested), y)
    let four <- proved(EmptyL, EmptyL.hyp(nested), y)
    let five <- proved(EmptyL, EmptyL.hyp(x), Times(Plain, Slash(Rightward, Plain, y, y), x))
    return (one, two, three, four, five)

define units() : Bool * Bool * Bool * Bool * Bool !{} =
    let x <- a()
    let one <- invalid(EmptyL, EmptyL.empty, One)
    let two <- proved(UnitL, UnitL.empty, One)
    let three <- proved(UnitL, UnitL.hyp(Times(Plain, One, x)), x)
    let four <- proved(UnitL, UnitL.hyp(x), Times(Plain, x, One))
    let five <- refuted(UnitL, UnitL.hyp(x), One)
    return (one, two, three, four, five)

test "ordinary L refuses empty hypotheses even inside a nonempty goal" =
    expect empty_antecedents() == (true, true, true, true, true)

test "the multiplicative unit and the empty antecedent are independent options" =
    expect units() == (true, true, true, true, true)
```

The modalities give $\Diamond_m \Box^{\downarrow}_m a \vdash a$ and $a \vdash \Box^{\downarrow}_m \Diamond_m a$, and only when the two modalities have the same mode. The first test below refutes the converse $a \vdash \Diamond_m \Box^{\downarrow}_m a$ of the first law, and it refutes the converse $\Box^{\downarrow}_m \Diamond_m a \vdash a$ of the second in $\mathbf{L}$ with the same unary mode. It also checks that a bracket around an argument blocks application and that a bracket around the whole application gives a diamond.

The second test concerns links. Linking mode $j$ to mode $i$ gives $a \bullet_j b \vdash a \bullet_i b$ and $a /_i b \vdash a /_j b$ and neither converse, and exchange in mode $j$ does not license exchange in mode $i$. The third test checks that under the equation of the theory `MarkedExchange` a bracketed constituent may cross its sister and an unbracketed one may not.

```qvr
#! The unary modes "island" and "quote".
deduction signature IslandAndQuote
    extends Calculi.Modal
    rule island_mode : |- unary(Named("island"))
    rule quote_mode : |- unary(Named("quote"))

#! The unary mode "quote" alone.
deduction signature QuoteOnly
    extends Calculi.Modal
    rule quote_mode : |- unary(Named("quote"))

#! The binary modes "ordered" and "mobile".
deduction signature OrderedAndMobile
    extends Calculi.Core
    rule ordered_mode : |- binary(Named("ordered"))
    rule mobile_mode : |- binary(Named("mobile"))

#! The link from "mobile" to "ordered".
deduction signature MobileToOrdered
    extends Calculi.Linking
    rule mobile_link : |- link(Named("mobile"), Named("ordered"))

#! The unary mode "move".
deduction signature Move
    extends Calculi.Modal
    rule move_mode : |- unary(Named("move"))

#! Exchange of the mode "mobile".
view mobile_exchange : A.NLP -> Calculi.Core
    Structure => Item
    fork(x, y) => node(Named("mobile"), x, y)

#! A bracket of mode "move" exchanges with its plain sister.
view marked_move : A.MarkedExchange -> Calculi.Core
    Structure => Item
    fork(x, y) => node(Plain, x, y)
    mark(x) => bracket(Named("move"), x)

deduction Modes[W = std.semiring.Boolean] : Domain -> Domain
    extends Calculi.Core, Calculi.Products, IslandAndQuote, Calculi.associative_plain

deduction Quoted[W = std.semiring.Boolean] : Domain -> Domain
    extends Calculi.Core, Calculi.Products, QuoteOnly

deduction Mixed[W = std.semiring.Boolean] : Domain -> Domain
    extends Calculi.Core, Calculi.Products, OrderedAndMobile, mobile_exchange

deduction Linked[W = std.semiring.Boolean] : Domain -> Domain
    extends Calculi.Core, Calculi.Products, OrderedAndMobile, mobile_exchange, MobileToOrdered

deduction Controlled[W = std.semiring.Boolean] : Domain -> Domain
    extends Calculi.Core, Calculi.Products, Move, marked_move

define modalities() : Bool * Bool * Bool * Bool * Bool * Bool * Bool !{} =
    let x <- a()
    let y <- b()
    let m = Named("island")
    let n = Named("quote")
    let f = Slash(Rightward, Plain, x, y)
    let one <- proved(Modes, Modes.hyp(Diamond(m, Box(m, x))), x)
    let two <- proved(Modes, Modes.hyp(x), Box(m, Diamond(m, x)))
    let three <- refuted(Modes, Modes.hyp(x), Diamond(m, Box(m, x)))
    let four <- refuted(Modes, Modes.hyp(Diamond(m, Box(n, x))), x)
    let five <- refuted(Modes, Modes.node(Plain, Modes.hyp(f), Modes.bracket(m, Modes.hyp(y))), x)
    let six <- proved(Modes, Modes.bracket(m, Modes.node(Plain, Modes.hyp(f), Modes.hyp(y))), Diamond(m, x))
    let seven <- invalid(Quoted, Quoted.hyp(Diamond(m, x)), Diamond(m, x))
    return (one, two, three, four, five, six, seven)

define linkage() : Bool * Bool * Bool * Bool * Bool * Bool !{} =
    let x <- a()
    let y <- b()
    let i = Named("ordered")
    let j = Named("mobile")
    let one <- refuted(Mixed, Mixed.hyp(Times(j, x, y)), Times(i, x, y))
    let two <- proved(Linked, Linked.hyp(Times(j, x, y)), Times(i, x, y))
    let three <- proved(Linked, Linked.hyp(Slash(Rightward, i, x, y)), Slash(Rightward, j, x, y))
    let four <- refuted(Linked, Linked.hyp(Times(i, x, y)), Times(j, x, y))
    let five <- refuted(Linked, Linked.hyp(Slash(Rightward, j, x, y)), Slash(Rightward, i, x, y))
    let six <- refuted(Mixed, Mixed.hyp(Times(i, x, y)), Times(i, y, x))
    return (one, two, three, four, five, six)

define controlled() : Bool * Bool * Bool !{} =
    let x <- a()
    let y <- b()
    let m = Named("move")
    let f = Slash(Rightward, Plain, x, y)
    let one <- proved(Controlled, Controlled.node(Plain, Controlled.bracket(m, Controlled.hyp(Box(m, y))), Controlled.hyp(f)), x)
    let two <- refuted(Controlled, Controlled.node(Plain, Controlled.hyp(y), Controlled.hyp(f)), x)
    let three <- refuted(Controlled, Controlled.node(Plain, Controlled.bracket(m, Controlled.hyp(y)), Controlled.hyp(f)), x)
    return (one, two, three)

define second_converse() : Bool !{} =
    let x <- a()
    let m = Named("island")
    refuted(Modes, Modes.hyp(Box(m, Diamond(m, x))), x)

test "brackets protect boundaries and distinguish diamond from its right adjoint" =
    expect modalities() == (true, true, true, true, true, true, true)
    expect second_converse()

test "hybrid linkage is directional for products and contravariant for division" =
    expect linkage() == (true, true, true, true, true, true)

test "only marked structural subtrees may cross the controlled boundary" =
    expect controlled() == (true, true, true)
```

A single directed postulate has narrower consequences than the equation of `MarkedExchange`. The postulate below, a rule of the deduction, lets a marked constituent on the right of its sister be read on the left. With it, a leftward functor can take a marked argument that follows it, and a second functor can compose across the first. The test checks that both derivations are refuted without the postulate and that the second is refuted when the argument is unmarked.

```qvr
#! A bracket of mode "move" on the right of its plain sister is read on its left.
deduction signature MoveLeft
    extends Move
    rule move_left : sub(node(Plain, Y, bracket(Named("move"), X))) |- alt(node(Plain, Y, bracket(Named("move"), X)), node(Plain, bracket(Named("move"), X), Y))

deduction Based[W = std.semiring.Boolean] : Domain -> Domain
    extends Calculi.Core, Calculi.Products, Move, Calculi.associative_plain

deduction Mobile[W = std.semiring.Boolean] : Domain -> Domain
    extends Calculi.Core, Calculi.Products, MoveLeft, Calculi.associative_plain

define control() : Bool * Bool * Bool * Bool * Bool * Bool !{} =
    let m = Named("move")
    let x = Atom("A")
    let y = Atom("B")
    let z = Atom("C")
    let f = Slash(Rightward, Plain, x, y)
    let g = Slash(Leftward, Plain, z, x)
    let left = Slash(Leftward, Plain, x, y)
    let hole = Diamond(m, Box(m, y))
    let target = Slash(Rightward, Plain, x, hole)
    let crossing_goal = Slash(Rightward, Plain, z, hole)
    let plain_goal = Slash(Rightward, Plain, z, y)
    let one <- proved(Based, Based.hyp(f), target)
    let two <- refuted(Based, Based.hyp(left), target)
    let three <- proved(Mobile, Mobile.hyp(left), target)
    let four <- refuted(Based, Based.node(Plain, Based.hyp(f), Based.hyp(g)), crossing_goal)
    let five <- proved(Mobile, Mobile.node(Plain, Mobile.hyp(f), Mobile.hyp(g)), crossing_goal)
    let six <- refuted(Mobile, Mobile.node(Plain, Mobile.hyp(f), Mobile.hyp(g)), plain_goal)
    return (one, two, three, four, five, six)

test "the weighted control rules have distinct structural premises" =
    expect control() == (true, true, true, true, true, true)
```

The additives share a context where the product splits it. One occurrence of $a$ proves both conjuncts of $a \wedge a$ and not both factors of $a \bullet a$, and a disjunction in the antecedent requires the goal from each disjunct. Among the resource laws, expansion identifies equal sisters, weakening discards a sister on its declared side, and contraction copies a resource. A deduction cannot bound the number of times a rule is used, and so the calculus with contraction is the calculus `Calc` of [`sequents`](sequents.qvr.md), contracts only within a budget, and so the sequent $a \vdash a \bullet a$ is incomplete at budget zero and proved at budget one.

```qvr
#! L with the additives.
deduction AdditiveL[W = std.semiring.Boolean] : Domain -> Domain
    extends Calculi.Core, Calculi.Products, Calculi.Additives, Calculi.associative_plain

#! Weakening of the plain mode on the right.
deduction signature WeakRight
    extends Calculi.Weakening
    rule weak_right : |- weaken(Rightward, Plain)

#! Weakening of the plain mode on the left.
deduction signature WeakLeft
    extends Calculi.Weakening
    rule weak_left : |- weaken(Leftward, Plain)

#! Expansion of the plain mode.
deduction signature PlainExpansion
    extends Calculi.Expansion
    rule plain_expansion : |- expand(Plain)

deduction RightWeakened[W = std.semiring.Boolean] : Domain -> Domain
    extends Calculi.Core, Calculi.Products, WeakRight

deduction LeftWeakened[W = std.semiring.Boolean] : Domain -> Domain
    extends Calculi.Core, Calculi.Products, WeakLeft

deduction Expanded[W = std.semiring.Boolean] : Domain -> Domain
    extends Calculi.Core, Calculi.Products, PlainExpansion

define additives() : Bool * Bool * Bool * Bool * Bool * Bool * Bool * Bool !{} =
    let x <- a()
    let y <- b()
    let one <- proved(AdditiveL, AdditiveL.hyp(x), Meet(x, x))
    let two <- proved(AdditiveL, AdditiveL.hyp(Meet(x, y)), y)
    let three <- proved(AdditiveL, AdditiveL.hyp(y), Join(x, y))
    let four <- proved(AdditiveL, AdditiveL.hyp(Join(x, y)), Join(y, x))
    let five <- refuted(AdditiveL, AdditiveL.hyp(Join(x, y)), x)
    let six <- refuted(AdditiveL, AdditiveL.hyp(x), Meet(x, y))
    let seven <- refuted(AdditiveL, AdditiveL.hyp(x), Times(Plain, x, x))
    let eight <- invalid(Calculi.NL, Calculi.NL.hyp(x), Join(x, y))
    return (one, two, three, four, five, six, seven, eight)

define witnessed(calc : Calc.Calculus, s : Calc.Sequent, limit : Int) : Bool !{} =
    let result <- Calc.search(calc, s, limit)
    case result
        Calc.Proved(proof) =>
            Calc.check(calc, s, proof)
        _ =>
            return false

define incomplete(calc : Calc.Calculus, s : Calc.Sequent) : Bool !{} =
    let result <- Calc.prove(calc, s)
    case result
        Calc.Incomplete =>
            return true
        _ =>
            return false

define is_invalid(result : Calc.Result) : Bool !{} =
    case result
        Calc.Invalid =>
            return true
        _ =>
            return false

define resources() : Bool * Bool * Bool * Bool * Bool * Bool * Bool * Bool !{} =
    let x <- a()
    let y <- b()
    let pair = Calculi.NL.node(Plain, Calculi.NL.hyp(x), Calculi.NL.hyp(y))
    let copy = Calc.Entails(Calc.Hyp(x), Times(Plain, x, x))
    let contraction = Calc.With(Calc.Contract(Plain), Calc.NL)
    let one <- refuted(Calculi.NL, pair, x)
    let two <- proved(RightWeakened, RightWeakened.node(Plain, RightWeakened.hyp(x), RightWeakened.hyp(y)), x)
    let three <- refuted(LeftWeakened, LeftWeakened.node(Plain, LeftWeakened.hyp(x), LeftWeakened.hyp(y)), x)
    let four <- refuted(Expanded, Expanded.node(Plain, Expanded.hyp(x), Expanded.hyp(y)), x)
    let five <- proved(Expanded, Expanded.node(Plain, Expanded.hyp(x), Expanded.hyp(x)), x)
    let six <- incomplete(contraction, copy)
    let seven <- witnessed(contraction, copy, 1)
    let found <- Calc.search(contraction, copy, -1)
    let eight <- is_invalid(found)
    return (one, two, three, four, five, six, seven, eight)

test "the additives share context and product splits it" =
    expect additives() == (true, true, true, true, true, true, true, true)

test "weakening, expansion and contraction act in their declared directions" =
    expect resources() == (true, true, true, true, true, true, true, true)
```

## Certificates written by hand

The certificate below proves $a/b \circ b \vdash a$ by the left rule for division, with $b \vdash b$ and $a \vdash a$ as premises. The test checks four ways of going wrong, each of which `diagnose` reports with the expected reason: the same certificate against the goal $b$ is unlicensed, one subproof where the rule has two is a wrong arity, an exchange step in $\mathbf{NL}$ is unlicensed, and a root with a disjunction is ill formed in $\mathbf{NL}$. A fifth case puts a right rule for division where the first premise $b \vdash b$ should be closed, and the test checks that the report names the first child, path $[0]$.

The remaining tests of the block concern structural steps. The first takes three sequents in which a structural step leaves an empty structure beside a plain sister, by weakening, by expansion and by a postulate that loosens a named fork, and checks that search proves each with a certificate that the checker accepts. The property after it states the same agreement exhaustively for the sequents $(x \circ_k y) \circ_m z \vdash a$, where each of the three pieces is empty, $a$, $b$ or $a/b$, each fork is plain or named, and the calculus has one of six structural extensions: whatever certificate search returns, `check` accepts. The last two tests call the exported `instantiate` and `relates` directly. `instantiate` permutes the hypotheses that a postulate moves and returns nothing when the structure does not match the pattern or when the result uses an unbound slot. `relates` holds of the pairs of structures that each law rewrites and fails on the sampled pairs that it does not.

```qvr
define rule() : Calc.Step !{} =
    let x <- a()
    let y <- b()
    return Calc.Premises(Calc.DivisionL(Rightward, Calc.Here), Calc.Entails(Calc.Hyp(y), y), Calc.Entails(Calc.Hyp(x), x))

define reason(found : D.Option[Calc.Issue]) : String !{} =
    case found
        D.None =>
            return "proves"
        D.Some(Calc.At(_, _, Calc.IllFormedRoot)) =>
            return "ill-formed root"
        D.Some(Calc.At(_, _, Calc.CannotClose)) =>
            return "cannot close"
        D.Some(Calc.At(_, _, Calc.WrongArity(_, _))) =>
            return "wrong arity"
        D.Some(Calc.At(_, _, Calc.UnlicensedStep(_))) =>
            return "unlicensed"

define by_hand() : String * String * String * String * String !{} =
    let x <- a()
    let y <- b()
    let f = Slash(Rightward, Plain, x, y)
    let step <- rule()
    let proof = Calc.Split(step, Calc.Close, Calc.Close)
    let antecedent = Calc.Combine(Plain, Calc.Hyp(f), Calc.Hyp(y))
    let good <- Calc.diagnose(Calc.NL, Calc.Entails(antecedent, x), proof)
    let other_goal <- Calc.diagnose(Calc.NL, Calc.Entails(antecedent, y), proof)
    let one_child <- Calc.diagnose(Calc.NL, Calc.Entails(antecedent, x), Calc.Apply(step, Calc.Close))
    let swap = Calc.Premise(Calc.Structural(Calc.Exchange(Plain), Calc.Here, antecedent), Calc.Entails(Calc.Combine(Plain, Calc.Hyp(y), Calc.Hyp(f)), x))
    let exchanged <- Calc.diagnose(Calc.NL, Calc.Entails(antecedent, x), Calc.Apply(swap, proof))
    let outside <- Calc.diagnose(Calc.NL, Calc.Entails(Calc.Hyp(Join(x, y)), x), Calc.Close)
    let r1 <- reason(good)
    let r2 <- reason(other_goal)
    let r3 <- reason(one_child)
    let r4 <- reason(exchanged)
    let r5 <- reason(outside)
    return (r1, r2, r3, r4, r5)

# The first subproof applies the right rule for division to b ⊢ b, whose goal
# is atomic, so the certificate fails at the first child, path [0].
define deeper() : Bool !{} =
    let x <- a()
    let y <- b()
    let f = Slash(Rightward, Plain, x, y)
    let application = Calc.Premises(Calc.DivisionL(Rightward, Calc.Here), Calc.Entails(Calc.Hyp(y), y), Calc.Entails(Calc.Hyp(x), x))
    let proof = Calc.Split(application, Calc.Apply(Calc.Premise(Calc.DivisionR(Rightward), Calc.Entails(Calc.Hyp(y), y)), Calc.Close), Calc.Close)
    let found <- Calc.diagnose(Calc.NL, Calc.Entails(Calc.Combine(Plain, Calc.Hyp(f), Calc.Hyp(y)), x), proof)
    case found
        D.Some(Calc.At(D.Cons(0, D.Nil), _, Calc.UnlicensedStep(_))) =>
            return true
        _ =>
            return false

test "a changed goal or a fabricated subproof fails the check" =
    expect by_hand() == ("proves", "unlicensed", "wrong arity", "unlicensed", "ill-formed root")
    expect deeper()
```

```qvr
define labelled() : Mode !{} =
    return Named("k")

# NL with a named binary mode and empty antecedents.
define with_label() : Calc.Calculus !{} =
    let n <- labelled()
    return Calc.With(Calc.BinaryMode(n), Calc.With(Calc.AllowEmpty, Calc.NL))

define emptied() : Bool * Bool * Bool !{} =
    let n <- labelled()
    let x <- a()
    let y <- b()
    let calc <- with_label()
    let inner = Calc.Combine(n, Calc.Empty, Calc.Hyp(y))
    let dropped = Calc.Entails(Calc.Combine(Plain, inner, Calc.Hyp(x)), x)
    let one <- witnessed(Calc.With(Calc.Weaken(Rightward, n), calc), dropped, 0)
    let twins = Calc.Entails(Calc.Combine(Plain, Calc.Combine(n, Calc.Empty, Calc.Empty), Calc.Hyp(x)), x)
    let two <- witnessed(Calc.With(Calc.Expand(n), calc), twins, 0)
    let loosen = Calc.Postulate(Calc.Fork(n, Calc.Slot(0), Calc.Slot(1)), Calc.Fork(Plain, Calc.Slot(0), Calc.Slot(1)))
    let three <- witnessed(Calc.With(loosen, calc), Calc.Entails(inner, y), 0)
    return (one, two, three)

test "a structural step that leaves an empty structure beside a plain sister is checked" =
    expect emptied() == (true, true, true)

# A hypothesis, or the empty structure, in a generated antecedent.
family Piece : Type deriving (Eq, Show)
    constructor Nothing : Piece
    constructor PieceA : Piece
    constructor PieceB : Piece
    constructor Functor : Piece

family Joint : Type deriving (Eq, Show)
    constructor Unlabelled : Joint
    constructor Labelled : Joint

family Extension : Type deriving (Eq, Show)
    constructor DropRight : Extension
    constructor DropLeft : Extension
    constructor Merge : Extension
    constructor Loosen : Extension
    constructor Swap : Extension
    constructor Rebracket : Extension

define piece(p : Piece) : Calc.Structure !{} =
    let x <- a()
    let y <- b()
    case p
        Nothing =>
            return Calc.Empty
        PieceA =>
            return Calc.Hyp(x)
        PieceB =>
            return Calc.Hyp(y)
        Functor =>
            return Calc.Hyp(Slash(Rightward, Plain, x, y))

define joint(j : Joint) : Mode !{} =
    case j
        Unlabelled =>
            return Plain
        Labelled =>
            labelled()

define extension(e : Extension) : Calc.Calculus !{} =
    let n <- labelled()
    let calc <- with_label()
    case e
        DropRight =>
            return Calc.With(Calc.Weaken(Rightward, n), calc)
        DropLeft =>
            return Calc.With(Calc.Weaken(Leftward, n), calc)
        Merge =>
            return Calc.With(Calc.Expand(n), calc)
        Loosen =>
            return Calc.With(Calc.Postulate(Calc.Fork(n, Calc.Slot(0), Calc.Slot(1)), Calc.Fork(Plain, Calc.Slot(0), Calc.Slot(1))), calc)
        Swap =>
            return Calc.With(Calc.Exchange(n), calc)
        Rebracket =>
            return Calc.With(Calc.Associate(Plain), calc)

# Whether search on (x ∘k y) ∘m z ⊢ a returns only a certificate that the
# checker accepts.
define search_checked(outer : Joint, inner : Joint, x : Piece, y : Piece, z : Piece, e : Extension) : Bool !{} =
    let calc <- extension(e)
    let m <- joint(outer)
    let k <- joint(inner)
    let l <- piece(x)
    let r <- piece(y)
    let w <- piece(z)
    let goal <- a()
    let s = Calc.Entails(Calc.Combine(m, Calc.Combine(k, l, r), w), goal)
    let result <- Calc.prove(calc, s)
    case result
        Calc.Proved(p) =>
            Calc.check(calc, s, p)
        _ =>
            return true

property "search returns only certificates that the checker accepts" forall (outer : Joint, inner : Joint, x : Piece, y : Piece, z : Piece, e : Extension) =
    expect search_checked(outer, inner, x, y, z, e)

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

# The marked-exchange postulate moves a bracketed pair past its sister: the
# hypotheses a, b, c at positions 0, 1, 2 come out in the order c, a, b.
define instances() : Bool * Bool * Bool !{} =
    let x <- a()
    let y <- b()
    let z <- c()
    let m = Named("move")
    let before = Calc.Fork(Plain, Calc.Mark(m, Calc.Slot(0)), Calc.Slot(1))
    let after = Calc.Fork(Plain, Calc.Slot(1), Calc.Mark(m, Calc.Slot(0)))
    let pair = Calc.Bracket(m, Calc.Combine(Plain, Calc.Hyp(x), Calc.Hyp(y)))
    let moved <- Calc.instantiate(before, after, Calc.Combine(Plain, pair, Calc.Hyp(z)))
    let unmarked <- Calc.instantiate(before, after, Calc.Combine(Plain, Calc.Hyp(z), pair))
    let unbound <- Calc.instantiate(before, Calc.Fork(Plain, Calc.Slot(2), Calc.Slot(1)), Calc.Combine(Plain, pair, Calc.Hyp(z)))
    let one <- permuted(moved, Calc.Combine(Plain, Calc.Hyp(z), pair), D.Cons(2, D.Cons(0, D.Cons(1, D.Nil))))
    let two <- absent(unmarked)
    let three <- absent(unbound)
    return (one, two, three)

define permuted(found : D.Option[Calc.Structure * D.List[Int]], expected : Calc.Structure, order : D.List[Int]) : Bool !{} =
    case found
        D.Some((w, positions)) =>
            let shape <- Calc.structure_eq(w, expected)
            let same <- D.List.eq[Int](D.eq_int, positions, order)
            return shape && same
        D.None =>
            return false

define absent(found : D.Option[Calc.Structure * D.List[Int]]) : Bool !{} =
    case found
        D.None =>
            return true
        _ =>
            return false

define relations() : Bool * Bool * Bool * Bool * Bool * Bool * Bool * Bool !{} =
    let x <- a()
    let y <- b()
    let z <- c()
    let n <- labelled()
    let p = Calc.Hyp(x)
    let q = Calc.Hyp(y)
    let r = Calc.Hyp(z)
    let pq = Calc.Combine(Plain, p, q)
    let qp = Calc.Combine(Plain, q, p)
    let left = Calc.Combine(Plain, pq, r)
    let right = Calc.Combine(Plain, p, Calc.Combine(Plain, q, r))
    let loosen = Calc.Postulate(Calc.Fork(n, Calc.Slot(0), Calc.Slot(1)), Calc.Fork(Plain, Calc.Slot(0), Calc.Slot(1)))
    let one <- Calc.relates(Calc.Exchange(Plain), pq, qp)
    let two <- Calc.relates(Calc.Exchange(Plain), pq, pq)
    let three <- Calc.relates(Calc.Associate(Plain), left, right)
    let four <- Calc.relates(Calc.Associate(Plain), right, left)
    let five <- Calc.relates(Calc.Weaken(Rightward, Plain), pq, p)
    let six <- Calc.relates(Calc.Weaken(Rightward, Plain), pq, q)
    let seven <- Calc.relates(Calc.Contract(Plain), p, Calc.Combine(Plain, p, p))
    let eight <- Calc.relates(loosen, Calc.Combine(n, Calc.Empty, q), q)
    return (one, not two, three, four, five, not six, seven, eight)

test "a postulate instance permutes the hypotheses it moves" =
    expect instances() == (true, true, true)

test "each structural law relates the structures it rewrites and no others" =
    expect relations() == (true, true, true, true, true, true, true, true)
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
