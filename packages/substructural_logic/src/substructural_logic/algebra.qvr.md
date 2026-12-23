---
title: "Structural laws and residuation"
description: "Checks structural equations, two-sided residuation and unary adjunction in finite models, including a noncommutative product of subsets."
---

The denotation of an antecedent may depend on its bracketing, on the order of its parts, on both or on neither. Let $x \circ y$ denote the combination of two sister constituents. Associativity makes the bracketing immaterial and commutativity lets the sisters exchange places, and neither requirement implies the other. This module states the two requirements as equational theories, checks finite models that separate them, and then relates the product to the two divisions of the [Lambek calculus](lambek.qvr.md) by residuation.

The theories here describe denotations. The sequent calculi with the same names are built in [`substructural_logic.sequents`](sequents.qvr.md), where association and exchange are laws added to a calculus and not equations on a carrier.

## Four theories of combination

The theory `NL` has one sort and one binary operation, `fork`, which satisfies no equation. `NLP` includes `NL` and adds exchange, and `L` includes `NL` and adds association with the order of the leaves fixed. Since both extensions use the same operation, their sum `LP = L + NLP over NL` has one product and two equations. The views `l_into_lp` and `nlp_into_lp` send each summand into the sum, and so a model of `LP` yields a model of each summand as its reduct along the corresponding view. `Intersection` interprets `fork` as Boolean conjunction, and `Associative` and `Commutative` are its two reducts.

The converse does not hold, since a model of one summand need not expand to a model of the sum. For instance, the product $x \circ y = x$ on two elements is associative, but a model with this product cannot acquire exchange while keeping its operation. Neither inclusion of `NL` is declared conservative. The annotation `[search=2]` asks the checker to enumerate the models of `NL` with at most two elements and to record one that has no expansion, as the [reference for theories](https://quivers.dev/reference/qvr/theories/) describes. For the extension by exchange the checker can also use the model of subsets declared at the end of this module, and for association it finds a countermodel of size two by the bounded search.

The Boolean operation $x \circ y = \neg(x \wedge y)$ separates the two laws in the other direction. It is commutative, and it fails associativity at $x = y = 1$ and $z = 0$, where $(x \circ y) \circ z = 1$ and $x \circ (y \circ z) = 0$. The declaration of `CommutativeOnly` below states that this operation satisfies exchange. The strict loader `quivers.dsl.load`, which the host check `checks/test_strict_load.py` runs, verifies the equations of each declared model at every assignment, and `qvr test` alone does not. The test evaluates the two bracketings at the assignment just given.

```qvr
#! A binary operation on the denotations of antecedents.
export theory NL
    sorts Structure
    operations
        fork : Structure, Structure -> Structure

#! Exchange in a binary structure.
export theory NLP
    include NL [search=2]
    equations
        exchange : fork(x, y) = fork(y, x)

#! Association with fixed leaf order.
export theory L
    include NL [search=2]
    equations
        associate : fork(fork(x, y), z) = fork(x, fork(y, z))

#! Association and exchange for the same binary operation.
export theory LP = L + NLP over NL

view l_into_lp : L -> LP
    fork => fork

view nlp_into_lp : NLP -> LP
    fork => fork

define both(a : Bool, b : Bool) : Bool !{} =
    return a && b

model Intersection of LP
    Structure = Bool
    fork = both

model Associative = reduct Intersection along l_into_lp
model Commutative = reduct Intersection along nlp_into_lp

define nand(x : Bool, y : Bool) : Bool !{} =
    if x && y then
        return false
    else
        return true

model CommutativeOnly of NLP
    Structure = Bool
    fork = nand

define reassociate() : Bool * Bool !{} =
    let xy <- nand(true, true)
    let yz <- nand(true, false)
    let left <- nand(xy, false)
    let right <- nand(true, yz)
    return (left, right)

test "exchange alone allows distinct bracketings" =
    expect reassociate() == (true, false)
```

## Units and marked exchange

`Unital` adds a two-sided unit, `empty`, to `NL`, independently of either structural law. `MarkedExchange` adds a unary operation, `mark`, and one equation, which lets a marked constituent exchange places with its sister. The equation licenses movement in both directions, so a grammar that permits only one direction needs a directed postulate of the kind the [sequent calculi](sequents.qvr.md) provide.

The two models below interpret both theories over the Booleans. `UnitWitness` takes conjunction as the product and `true` as its unit. `MarkWitness` interprets the mark as the identity, which gives a model of `MarkedExchange` whenever the product is commutative, as conjunction is.

```qvr
#! A two-sided unit for the binary operation.
export theory Unital
    include NL
    operations
        empty : -> Structure
    equations
        left_unit : fork(empty, x) = x
        right_unit : fork(x, empty) = x

#! Exchange of a marked subtree with its sister.
export theory MarkedExchange
    include NL
    operations
        mark : Structure -> Structure
    equations
        marked_exchange : fork(mark(x), y) = fork(y, mark(x))

define whole() : Bool !{} =
    return true

define mark_identity(a : Bool) : Bool !{} =
    return a

model UnitWitness of Unital
    Structure = Bool
    empty = whole
    fork = both

model MarkWitness of MarkedExchange
    Structure = Bool
    mark = mark_identity
    fork = both
```

## Residuation

Write $x \leq y$ for $x \wedge y = x$, the order that a meet operation induces. The product and the two divisions are residuated when, for all $x$, $y$ and $z$,

$$
y \leq x \backslash z \quad\Longleftrightarrow\quad x \circ y \leq z
\quad\Longleftrightarrow\quad x \leq z/y.
$$

An equational theory cannot state these biconditionals directly, and so `Residuated` states inequalities that imply them. For fixed $x$, multiplication on the left by $x$ and $x \backslash {-}$ form an adjoint pair as soon as both are monotone and the unit and counit inequalities hold. For instance, if $x \circ y \leq z$, then $y \leq x \backslash (x \circ y) \leq x \backslash z$ by the unit and monotonicity. Conversely, if $y \leq x \backslash z$, then $x \circ y \leq x \circ (x \backslash z) \leq z$ by monotonicity and the counit. The pair for the other division follows in the same way with $y$ fixed.

`MeetOrder` below is the theory of a meet semilattice, and `Residuated` adds the product, `under` for $x \backslash z$ and `over` for $z / y$. Each of its eight equations writes one inequality $s \leq t$ as $s \wedge t = s$. The model `Two` interprets the product as Boolean conjunction and the two divisions as implication, and the strict loader verifies the eight equations at every assignment of Booleans.

```qvr
#! The order induced by a meet operation.
export theory MeetOrder
    sorts V
    operations
        meet : V, V -> V
    equations
        idempotent : meet(x, x) = x
        commutative : meet(x, y) = meet(y, x)
        associative : meet(meet(x, y), z) = meet(x, meet(y, z))

#! An ordered product with a residual on each side.
export theory Residuated
    include MeetOrder
    operations
        product : V, V -> V
        under : V, V -> V
        over : V, V -> V
    equations
        left_monotone : meet(product(meet(x, y), z), product(y, z)) = product(meet(x, y), z)
        right_monotone : meet(product(x, meet(y, z)), product(x, z)) = product(x, meet(y, z))
        under_monotone : meet(under(x, meet(y, z)), under(x, z)) = under(x, meet(y, z))
        over_monotone : meet(over(meet(x, y), z), over(y, z)) = over(meet(x, y), z)
        under_unit : meet(y, under(x, product(x, y))) = y
        over_unit : meet(x, over(product(x, y), y)) = x
        under_counit : meet(product(x, under(x, z)), z) = product(x, under(x, z))
        over_counit : meet(product(over(z, y), y), z) = product(over(z, y), y)

define forward(a : Bool, b : Bool) : Bool !{} =
    if a then
        return b
    else
        return true

define reverse(a : Bool, b : Bool) : Bool !{} =
    forward(b, a)

model Two of Residuated
    V = Bool
    meet = both
    product = both
    under = forward
    over = reverse
```

## Unary modalities

The same argument applies to the unary pair $\Diamond$ and $\Box^\downarrow$. The theory `Modal` below states that both are monotone, that $x \leq \Box^\downarrow \Diamond x$ and that $\Diamond \Box^\downarrow x \leq x$. In the two-element model `Transparent` the diamond and its right adjoint both act as the identity.

The view `structural` at the end of the block reads the operation of `NL` as the product of a residuated structure. `Combinations` is the reduct of `Two` along it, which makes Boolean conjunction a declared model of `NL`.

```qvr
#! A unary adjunction on a meet semilattice.
export theory Modal
    include MeetOrder
    operations
        diamond : V -> V
        box : V -> V
    equations
        diamond_monotone : meet(diamond(meet(x, y)), diamond(y)) = diamond(meet(x, y))
        box_monotone : meet(box(meet(x, y)), box(y)) = box(meet(x, y))
        modal_unit : meet(x, box(diamond(x))) = x
        modal_counit : meet(diamond(box(x)), x) = diamond(box(x))

model Transparent of Modal
    V = Bool
    meet = both
    diamond = mark_identity
    box = mark_identity

view structural : NL -> Residuated
    Structure => V
    fork => product

model Combinations = reduct Two along structural
```

## A product that distinguishes the divisions

Since conjunction is commutative, the two divisions coincide in `Two`. To separate them, consider the subsets of $\{l, r\}$ with the product induced by left projection on points. If $Y$ is empty then $X \circ Y$ is empty, and otherwise $X \circ Y = X$. Thus $X \backslash Z$ is the whole set if $X \subseteq Z$ and the empty set otherwise, while $Z/Y$ is the whole set if $Y$ is empty and $Z$ otherwise.

The block below writes the four subsets as the constructors of `Region` and declares `Projection`, the model of `Residuated` with these operations. The strict loader verifies the eight equations of `Residuated`, and with them the two adjunctions, at every assignment of the four subsets. `Region` and its four operations are exported, and [`substructural_logic.lambek_logics`](lambek_logics.qvr.md) compares them with the groupoid semantics. `ProjectionProduct` is the corresponding model of `NL`, and `AssociativeOnly` declares the same product a model of `L`. The test evaluates the product at $\{l\}$ and $\{r\}$ in both orders, where the results differ, and evaluates each division once at these arguments.

```qvr
#! A subset of the two points l and r.
export family Region : Type deriving (Eq, Show)
    constructor Empty : Region
    constructor Left : Region
    constructor Right : Region
    constructor Full : Region

#! The intersection of two subsets.
export define intersect(a : Region, b : Region) : Region !{} =
    if a == b then
        return a
    else
        case (a, b)
            (Full, _) =>
                return b
            (_, Full) =>
                return a
            _ =>
                return Empty

#! The product of two subsets under left projection on points.
export define project(a : Region, b : Region) : Region !{} =
    if b == Empty then
        return Empty
    else
        return a

#! The left division of z by a: the points p with x p in z for every point x of a.
export define left_division(a : Region, z : Region) : Region !{} =
    let common <- intersect(a, z)
    if common == a then
        return Full
    else
        return Empty

#! The right division of z by b: the points p with p y in z for every point y of b.
export define right_division(z : Region, b : Region) : Region !{} =
    if b == Empty then
        return Full
    else
        return z

model Projection of Residuated
    V = Region
    meet = intersect
    product = project
    under = left_division
    over = right_division

model ProjectionProduct = reduct Projection along structural

model AssociativeOnly of L
    Structure = Region
    fork = project

test "the product of subsets need not commute" =
    expect project(a=Left, b=Right) == Left
    expect project(a=Right, b=Left) == Right
    expect left_division(a=Left, z=Right) == Empty
    expect right_division(z=Right, b=Left) == Right
```
