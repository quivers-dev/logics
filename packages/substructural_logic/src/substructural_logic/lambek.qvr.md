---
title: "Lambek calculi"
description: "Tests of the rules of the multimodal Lambek calculi on contrasting sequents, with certificates written by hand and calculi declared from the rule signatures."
---

The sequences of categories that derive a sentence differ according to whether order and bracketing both matter or only order does. A calculus that claims to separate these cases must prove the sequents that each structural permission licenses and refute their near neighbours. This module tests the deductions of [`substructural_logic.calculi`](calculi.qvr.md), and deductions declared here from their rule signatures, on such contrasting pairs of sequents. The formulas have every connective of [`substructural_logic`](../substructural_logic.qvr.md), in any number of named modes.

Most of the module is tests. They check a verdict for each sequent of a pair, the certificates that search returns, and certificates written by hand. The logics $\mathbf{NL}$ and $\mathbf{L}$, with their models, are in [`substructural_logic.lambek_logics`](lambek_logics.qvr.md) and [`substructural_logic.sequent_logics`](sequent_logics.qvr.md).

## Formulas

The formulas are those of the following grammar, in which a mode $m$ is either plain or named by a string.

$$
A, B ::= p \mid A /_m B \mid B \backslash_m A \mid A \bullet_m B \mid \Diamond_m A \mid \Box^{\downarrow}_m A \mid
\mathbf{1} \mid A \wedge B \mid A \vee B
$$

The formulas are defined in [`substructural_logic.calculi`](calculi.qvr.md), which this module re-exports. `Slash(d, m, a, b)` is $a /_m b$ when $d$ is `Rightward` and $b \backslash_m a$ when $d$ is `Leftward`. The result comes first and the argument second, as in the view. The block below also imports `substructural_logic.sequent_logics`, whose sequent calculi `Calc` and search `Find` the tests of contraction use.

```qvr
# This module tests the rules of the deductions of substructural_logic.calculi, and of deductions
# declared here from their signatures, through generic code over a deduction bounded by
# Calculi.Core.
# The contraction tests use the budgeted deduction in substructural_logic.sequents.search.
import std.data as D
import substructural_logic.sequent_logics as LL
import substructural_logic.algebra as A
import std.semiring
export import substructural_logic.calculi (Mode, Plain, Named, Direction, Leftward, Rightward, Formula, Atom, Slash, Times, Diamond, Box, One, Meet, Join)
import substructural_logic.calculi as Calculi

object Domain : FinSet 1
```

## Conformance

Each test in this section states a contrast between a sequent that holds and one that does not, where the two differ in a premise, an order, a modality, or a structural permission. Each calculus of a test is a deduction of [`substructural_logic.calculi`](calculi.qvr.md) or one declared below from its signatures, with its modes as facts and its structural equations through views. The helpers below fix what the tests mean by each outcome through `verdict`. `proved` requires a certificate from search that the deduction's checker accepts, and so each use of it also tests search against the checker. `refuted` requires that the closure contain no proof, and `invalid` that the sequent be outside the calculus.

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
    let r <- Calculi.NL.Certificate.search(facts, Calculi.NL.done(g, x), 100, 10000, Calculi.NL.SearchOrder.Earliest)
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

The additives share a context where the product splits it. One occurrence of $a$ proves both conjuncts of $a \wedge a$ and not both factors of $a \bullet a$, and a disjunction in the antecedent requires the goal from each disjunct. Among the resource laws, expansion identifies equal sisters, weakening discards a sister on its declared side, and contraction copies a resource. The deductions of `calculi` state no contraction, and so the calculus with contraction is a calculus of `Calc`, the sequent calculi of [`sequents`](sequents.qvr.md), whose search `Find` contracts only within a budget. The sequent $a \vdash a \bullet a$ is thus incomplete at budget zero and proved at budget one, and a negative budget makes the query invalid.

The last two tests of the block concern the limits of that search. The budget applies to each branch of a proof: at budget one, $a \circ b \vdash (a \bullet a) \bullet (b \bullet b)$ is proved with one contraction on each branch, while $a \vdash a \bullet (a \bullet a)$, which needs two contractions on one branch, is incomplete, and it is proved at budget two. With `bounded_search`, the search for $a \vdash a$ is incomplete at a limit of one item, and a limit of zero items makes the query invalid.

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

define witnessed(calc : LL.Calc.Calculus, s : LL.Calc.Sequent, limit : Int) : Bool !{} =
    let result <- LL.Find.search(calc, s, limit)
    case result
        LL.Calc.Proved(proof) =>
            LL.Calc.check(calc, s, proof)
        _ =>
            return false

define incomplete(calc : LL.Calc.Calculus, s : LL.Calc.Sequent) : Bool !{} =
    let result <- LL.Find.prove(calc, s)
    case result
        LL.Calc.Incomplete =>
            return true
        _ =>
            return false

define is_invalid(result : LL.Calc.Result) : Bool !{} =
    case result
        LL.Calc.Invalid =>
            return true
        _ =>
            return false

define resources() : Bool * Bool * Bool * Bool * Bool * Bool * Bool * Bool !{} =
    let x <- a()
    let y <- b()
    let pair = Calculi.NL.node(Plain, Calculi.NL.hyp(x), Calculi.NL.hyp(y))
    let copy = LL.Calc.Entails(LL.Calc.Hyp(x), Times(Plain, x, x))
    let contraction = LL.Calc.With(LL.Calc.Contract(Plain), LL.Calc.NL)
    let one <- refuted(Calculi.NL, pair, x)
    let two <- proved(RightWeakened, RightWeakened.node(Plain, RightWeakened.hyp(x), RightWeakened.hyp(y)), x)
    let three <- refuted(LeftWeakened, LeftWeakened.node(Plain, LeftWeakened.hyp(x), LeftWeakened.hyp(y)), x)
    let four <- refuted(Expanded, Expanded.node(Plain, Expanded.hyp(x), Expanded.hyp(y)), x)
    let five <- proved(Expanded, Expanded.node(Plain, Expanded.hyp(x), Expanded.hyp(x)), x)
    let six <- incomplete(contraction, copy)
    let seven <- witnessed(contraction, copy, 1)
    let found <- LL.Find.search(contraction, copy, -1)
    let eight <- is_invalid(found)
    return (one, two, three, four, five, six, seven, eight)

test "the additives share context and product splits it" =
    expect additives() == (true, true, true, true, true, true, true, true)

test "weakening, expansion and contraction act in their declared directions" =
    expect resources() == (true, true, true, true, true, true, true, true)

# A contraction on each branch, as against two on one branch.
define budgets() : Bool * Bool * Bool !{} =
    let x <- a()
    let y <- b()
    let twice = Times(Plain, x, x)
    let split = LL.Calc.Combine(Plain, LL.Calc.Hyp(x), LL.Calc.Hyp(y))
    let parallel = LL.Calc.Entails(split, Times(Plain, twice, Times(Plain, y, y)))
    let serial = LL.Calc.Entails(LL.Calc.Hyp(x), Times(Plain, x, twice))
    let calc = LL.Calc.With(LL.Calc.Contract(Plain), LL.Calc.NL)
    let separate <- witnessed(calc, parallel, 1)
    let short <- LL.Find.search(calc, serial, 1)
    let enough <- witnessed(calc, serial, 2)
    case short
        LL.Calc.Incomplete =>
            return (separate, true, enough)
        _ =>
            return (separate, false, enough)

define limited() : Bool * Bool !{} =
    let x <- a()
    let s = LL.Calc.Entails(LL.Calc.Hyp(x), x)
    let low <- LL.Find.bounded_search(LL.Calc.NL, s, 0, 1, 1000)
    let zero <- LL.Find.bounded_search(LL.Calc.NL, s, 0, 0, 1000)
    let bad <- is_invalid(zero)
    case low
        LL.Calc.Incomplete =>
            return (true, bad)
        _ =>
            return (false, bad)

test "the contraction budget counts copies on a branch" =
    expect budgets() == (true, true, true)

test "an item limit can cut a proof short and must be positive" =
    expect limited() == (true, true)
```

## Certificates written by hand

The certificate in the first block below proves $a/b \circ b \vdash a$ in the deduction `NL`: the elimination of the division at the fork, from the axioms at its two hypotheses and the demand for the fork. The test expects the deduction's checker to accept it and to refuse three variants. The same certificate against the goal $b$ is refused at the root, as is the certificate with the axiom for $b$ in place of the axiom for $a/b$. A demand that reads a fact the query does not have is refused at its first premise.

The test repeats the four checks in `L`. A deduction read through a view with structural equations records a conversion for the conclusion and for each premise of every rule, so a certificate of `L` has fields that a certificate of `NL` lacks, and it is written apart. Every conversion in it is empty.

The tests of the second block concern structural steps, in six deductions that extend the core with a binary mode $k$ and one structural extension each: weakening on the right or on the left, expansion, a link that loosens a fork of mode $k$ to a plain fork, exchange in mode $k$, and association in the plain mode. The first test takes three sequents in which a structural step leaves an empty structure beside a plain sister, by weakening, by expansion, and by loosening, and it expects search to prove each with a certificate that the checker accepts.

The property after it covers the sequents $(x \circ_k y) \circ_m z \vdash a$, where each of $x$, $y$, and $z$ is empty, $a$, $b$, or $a/b$, and each fork is plain or of mode $k$. This gives $4^3 \cdot 2^2 = 256$ sequents for each of the six deductions, 1,536 in all. The property expects search to finish on each, either refuting the sequent or returning a certificate that the checker accepts.

The last two tests check verdicts. For each structural law, one sequent that the law licenses is proved and a neighbour that it does not license is refuted, with both directions of association proved. And a product in an antecedent is unpacked into a fork of its own mode: $a /_k b$ applies to $b$ inside a product of mode $k$, and the plain $a / b$ does not.

```qvr
# The result of a certificate check: valid, invalid at the root, invalid at the first premise,
# or another answer.
family Replay : Type deriving (Eq, Show)
    constructor Accepted : Replay
    constructor AtRoot : Replay
    constructor AtFirst : Replay
    constructor Otherwise : Replay

define replay(module K : Deduction[W = std.semiring.Boolean] extends Calculi.Core, r : K.WitnessResult) : Replay !{} =
    case r
        K.WitnessResult.Valid =>
            return Accepted
        K.WitnessResult.Invalid_certificate(K.CertificatePath.root, _) =>
            return AtRoot
        K.WitnessResult.Invalid_certificate(K.CertificatePath.child(0, K.CertificatePath.root), _) =>
            return AtFirst
        _ =>
            return Otherwise

# A certificate written by hand for a/b ∘ b ⊢ a, checked in NL: the elimination of the division at
# the fork, from the axioms at its two hypotheses and the demand for the fork. Then the same
# certificate for the goal b, the certificate with the axiom for b where the axiom for a/b
# belongs, and the demand read from a fact the query does not have.
define by_hand() : Replay * Replay * Replay * Replay !{} =
    let x <- a()
    let y <- b()
    let f = Slash(Rightward, Plain, x, y)
    let left = Calculi.NL.hyp(f)
    let right = Calculi.NL.hyp(y)
    let g = Calculi.NL.node(Plain, left, right)
    let facts = Calculi.NL.weighted_cons(Calculi.NL.need(g, x), true, Calculi.NL.weighted_nil)
    let asked = Calculi.NL.Certificate.rule.demand(Calculi.NL.sub(g), g, x, Calculi.NL.Certificate.fact(Calculi.NL.need(g, x), 0))
    let functor = Calculi.NL.Certificate.rule.axiom(Calculi.NL.done(left, f), f, Calculi.NL.Certificate.rule.left_part(Calculi.NL.sub(left), Plain, left, right, asked))
    let argument = Calculi.NL.Certificate.rule.axiom(Calculi.NL.done(right, y), y, Calculi.NL.Certificate.rule.right_part(Calculi.NL.sub(right), Plain, left, right, asked))
    let proof = Calculi.NL.Certificate.rule.over_elim(Calculi.NL.done(g, x), left, Plain, x, y, right, functor, argument, asked)
    let swapped = Calculi.NL.Certificate.rule.over_elim(Calculi.NL.done(g, x), left, Plain, x, y, right, argument, argument, asked)
    let unread = Calculi.NL.Certificate.rule.demand(Calculi.NL.sub(g), g, x, Calculi.NL.Certificate.fact(Calculi.NL.need(g, x), 1))
    let good <- Calculi.NL.Certificate.check(facts, Calculi.NL.done(g, x), proof)
    let other_goal <- Calculi.NL.Certificate.check(facts, Calculi.NL.done(g, y), proof)
    let fabricated <- Calculi.NL.Certificate.check(facts, Calculi.NL.done(g, x), swapped)
    let missing <- Calculi.NL.Certificate.check(facts, Calculi.NL.sub(g), unread)
    let one <- replay(Calculi.NL, good)
    let two <- replay(Calculi.NL, other_goal)
    let three <- replay(Calculi.NL, fabricated)
    let four <- replay(Calculi.NL, missing)
    return (one, two, three, four)

# The same certificates in L. A deduction read through a view with structural equations records
# a conversion for the conclusion and for each premise of every rule, so a certificate of L has
# fields that a certificate of NL lacks. Here every conversion is empty.
define by_hand_associative() : Replay * Replay * Replay * Replay !{} =
    let x <- a()
    let y <- b()
    let f = Slash(Rightward, Plain, x, y)
    let none = Calculi.L.StructuralConversion.end
    let left = Calculi.L.hyp(f)
    let right = Calculi.L.hyp(y)
    let g = Calculi.L.node(Plain, left, right)
    let facts = Calculi.L.weighted_cons(Calculi.L.need(g, x), true, Calculi.L.weighted_nil)
    let asked = Calculi.L.Certificate.rule.demand(Calculi.L.sub(g), g, x, none, none, Calculi.L.Certificate.fact(Calculi.L.need(g, x), 0))
    let functor_part = Calculi.L.Certificate.rule.left_part(Calculi.L.sub(left), Plain, left, right, none, none, asked)
    let argument_part = Calculi.L.Certificate.rule.right_part(Calculi.L.sub(right), Plain, left, right, none, none, asked)
    let functor = Calculi.L.Certificate.rule.axiom(Calculi.L.done(left, f), f, none, none, functor_part)
    let argument = Calculi.L.Certificate.rule.axiom(Calculi.L.done(right, y), y, none, none, argument_part)
    let proof = Calculi.L.Certificate.rule.over_elim(Calculi.L.done(g, x), left, Plain, x, y, right, none, none, none, none, functor, argument, asked)
    let swapped = Calculi.L.Certificate.rule.over_elim(Calculi.L.done(g, x), left, Plain, x, y, right, none, none, none, none, argument, argument, asked)
    let unread = Calculi.L.Certificate.rule.demand(Calculi.L.sub(g), g, x, none, none, Calculi.L.Certificate.fact(Calculi.L.need(g, x), 1))
    let good <- Calculi.L.Certificate.check(facts, Calculi.L.done(g, x), proof)
    let other_goal <- Calculi.L.Certificate.check(facts, Calculi.L.done(g, y), proof)
    let fabricated <- Calculi.L.Certificate.check(facts, Calculi.L.done(g, x), swapped)
    let missing <- Calculi.L.Certificate.check(facts, Calculi.L.sub(g), unread)
    let one <- replay(Calculi.L, good)
    let two <- replay(Calculi.L, other_goal)
    let three <- replay(Calculi.L, fabricated)
    let four <- replay(Calculi.L, missing)
    return (one, two, three, four)

test "a changed goal or a fabricated subproof fails the check" =
    expect by_hand() == (Accepted, AtRoot, AtRoot, AtFirst)
    expect by_hand_associative() == (Accepted, AtRoot, AtRoot, AtFirst)
```

```qvr
# The binary mode "k" and the empty antecedent.
deduction signature LabelledMode
    extends Calculi.Empty
    rule k_mode : |- binary(Named("k"))

#! Weakening of the mode "k" on the right.
deduction signature LabelledWeakRight
    extends Calculi.Weakening
    rule k_weak_right : |- weaken(Rightward, Named("k"))

#! Weakening of the mode "k" on the left.
deduction signature LabelledWeakLeft
    extends Calculi.Weakening
    rule k_weak_left : |- weaken(Leftward, Named("k"))

#! Expansion of the mode "k".
deduction signature LabelledExpansion
    extends Calculi.Expansion
    rule k_expansion : |- expand(Named("k"))

#! A fork of mode "k" proves what the plain fork of its parts proves.
deduction signature Loosening
    extends Calculi.Linking
    rule loosen : |- link(Named("k"), Plain)

# The plain fork has a unit. Exchange holds of a second operation, the
# fork of mode "k". Renaming keeps the two operations distinct in Swap.
theory LabelledExchange = A.NLP renaming (fork => tagged)

view labelled_exchange : LabelledExchange -> Calculi.Core
    Structure => Item
    tagged(x, y) => node(Named("k"), x, y)

deduction DropRight[W = std.semiring.Boolean] : Domain -> Domain
    extends Calculi.Core, Calculi.Products, LabelledMode, LabelledWeakRight

deduction DropLeft[W = std.semiring.Boolean] : Domain -> Domain
    extends Calculi.Core, Calculi.Products, LabelledMode, LabelledWeakLeft

deduction Merge[W = std.semiring.Boolean] : Domain -> Domain
    extends Calculi.Core, Calculi.Products, LabelledMode, LabelledExpansion

deduction Loosen[W = std.semiring.Boolean] : Domain -> Domain
    extends Calculi.Core, Calculi.Products, LabelledMode, Loosening

deduction Swap[W = std.semiring.Boolean] : Domain -> Domain
    extends Calculi.Core, Calculi.Products, LabelledMode, labelled_exchange

deduction Rebracket[W = std.semiring.Boolean] : Domain -> Domain
    extends Calculi.Core, Calculi.Products, LabelledMode, Calculi.associative_plain

define labelled() : Mode !{} =
    return Named("k")

# Three sequents in which a structural step leaves an empty antecedent beside a plain sister:
# by weakening, by expansion, and by loosening a fork of mode "k" to a plain one.
define emptied() : Bool * Bool * Bool !{} =
    let k <- labelled()
    let x <- a()
    let y <- b()
    let one <- proved(DropRight, DropRight.node(Plain, DropRight.node(k, DropRight.empty, DropRight.hyp(y)), DropRight.hyp(x)), x)
    let two <- proved(Merge, Merge.node(Plain, Merge.node(k, Merge.empty, Merge.empty), Merge.hyp(x)), x)
    let three <- proved(Loosen, Loosen.node(k, Loosen.empty, Loosen.hyp(y)), y)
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
    constructor DropRightK : Extension
    constructor DropLeftK : Extension
    constructor MergeK : Extension
    constructor LoosenK : Extension
    constructor SwapK : Extension
    constructor RebracketPlain : Extension

define piece(module K : Deduction[W = std.semiring.Boolean] extends LabelledMode, p : Piece) : K.Item !{} =
    let x <- a()
    let y <- b()
    case p
        Nothing =>
            return K.empty
        PieceA =>
            return K.hyp(x)
        PieceB =>
            return K.hyp(y)
        Functor =>
            return K.hyp(Slash(Rightward, Plain, x, y))

define joint(j : Joint) : Mode !{} =
    case j
        Unlabelled =>
            return Plain
        Labelled =>
            labelled()

# Whether search in K on (x ∘k y) ∘m z ⊢ a finishes, refuting the sequent or proving it with a
# certificate that the checker accepts. A search cut off by its limits, a refused query, and any
# answer that search does not give fail the property.
define search_checked(module K : Deduction[W = std.semiring.Boolean] extends LabelledMode, outer : Joint, inner : Joint, x : Piece, y : Piece, z : Piece) : Bool !{} =
    let m <- joint(outer)
    let k <- joint(inner)
    let l <- piece(K, x)
    let r <- piece(K, y)
    let w <- piece(K, z)
    let goal <- a()
    let g = K.node(m, K.node(k, l, r), w)
    let facts = K.weighted_cons(K.need(g, goal), true, K.weighted_nil)
    let found <- K.Certificate.search(facts, K.done(g, goal), 10000, 1000000, K.SearchOrder.Earliest)
    case found
        K.WitnessResult.Proved(proof) =>
            let replayed <- K.Certificate.check(facts, K.done(g, goal), proof)
            case replayed
                K.WitnessResult.Valid =>
                    return true
                K.WitnessResult.Invalid_certificate(_, _) =>
                    return false
                K.WitnessResult.Invalid_query(_) =>
                    return false
                K.WitnessResult.Proved(_) =>
                    return false
                K.WitnessResult.Refuted =>
                    return false
                K.WitnessResult.Incomplete(_) =>
                    return false
        K.WitnessResult.Refuted =>
            return true
        K.WitnessResult.Incomplete(_) =>
            return false
        K.WitnessResult.Invalid_query(_) =>
            return false
        K.WitnessResult.Valid =>
            return false
        K.WitnessResult.Invalid_certificate(_, _) =>
            return false

define extended_search_checked(outer : Joint, inner : Joint, x : Piece, y : Piece, z : Piece, e : Extension) : Bool !{} =
    case e
        DropRightK =>
            search_checked(DropRight, outer, inner, x, y, z)
        DropLeftK =>
            search_checked(DropLeft, outer, inner, x, y, z)
        MergeK =>
            search_checked(Merge, outer, inner, x, y, z)
        LoosenK =>
            search_checked(Loosen, outer, inner, x, y, z)
        SwapK =>
            search_checked(Swap, outer, inner, x, y, z)
        RebracketPlain =>
            search_checked(Rebracket, outer, inner, x, y, z)

property "search refutes or certifies all 1,536 sequents across the six extensions" forall (outer : Joint, inner : Joint, x : Piece, y : Piece, z : Piece, e : Extension) =
    expect extended_search_checked(outer, inner, x, y, z, e)

# Each structural law rewrites the structures it states and no others: exchange swaps two
# sisters, association rebrackets in both directions, weakening drops the sister on its side,
# expansion merges equal sisters, and loosening reads a fork of mode "k" as a plain fork and not
# the converse.
define laws_rewrite() : Bool * Bool * Bool * Bool * Bool * Bool * Bool * Bool * Bool * Bool !{} =
    let k <- labelled()
    let x <- a()
    let y <- b()
    let z <- c()
    let one <- proved(Swap, Swap.node(k, Swap.hyp(x), Swap.hyp(y)), Times(k, y, x))
    let two <- refuted(Swap, Swap.node(Plain, Swap.hyp(x), Swap.hyp(y)), Times(Plain, y, x))
    let three <- proved(Rebracket, Rebracket.node(Plain, Rebracket.node(Plain, Rebracket.hyp(x), Rebracket.hyp(y)), Rebracket.hyp(z)), Times(Plain, x, Times(Plain, y, z)))
    let four <- proved(Rebracket, Rebracket.node(Plain, Rebracket.hyp(x), Rebracket.node(Plain, Rebracket.hyp(y), Rebracket.hyp(z))), Times(Plain, Times(Plain, x, y), z))
    let five <- proved(DropRight, DropRight.node(k, DropRight.hyp(x), DropRight.hyp(y)), x)
    let six <- refuted(DropRight, DropRight.node(k, DropRight.hyp(x), DropRight.hyp(y)), y)
    let seven <- proved(Merge, Merge.node(k, Merge.hyp(x), Merge.hyp(x)), x)
    let eight <- refuted(Merge, Merge.node(k, Merge.hyp(x), Merge.hyp(y)), x)
    let nine <- proved(Loosen, Loosen.node(k, Loosen.hyp(x), Loosen.hyp(y)), Times(Plain, x, y))
    let ten <- refuted(Loosen, Loosen.node(Plain, Loosen.hyp(x), Loosen.hyp(y)), Times(k, x, y))
    return (one, two, three, four, five, six, seven, eight, nine, ten)

test "each structural law relates the structures it rewrites and no others" =
    expect laws_rewrite() == (true, true, true, true, true, true, true, true, true, true)

# A product in an antecedent is unpacked into a fork of its own mode: a/b of mode "k" applies to
# b inside a product of mode "k", and a plain a/b does not.
define unpacked_at_its_mode() : Bool * Bool !{} =
    let k <- labelled()
    let x <- a()
    let y <- b()
    let at_k <- proved(Swap, Swap.hyp(Times(k, Slash(Rightward, k, x, y), y)), x)
    let plain <- refuted(Swap, Swap.hyp(Times(k, Slash(Rightward, Plain, x, y), y)), x)
    return (at_k, plain)

test "a product in an antecedent is unpacked into a fork of its own mode" =
    expect unpacked_at_its_mode() == (true, true)
```
