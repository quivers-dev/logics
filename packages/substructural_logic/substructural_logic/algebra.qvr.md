---
title: "Structural laws and residuation"
description: "Checks structural equations, two-sided residuation and unary adjunction in finite models, including a noncommutative product of subsets."
---

When does the denotation of an antecedent depend on its bracketing? Let $x \circ y$ denote the combination of
two sister constituents. Associativity makes the bracketing immaterial, while commutativity allows the sisters
to exchange places. The two requirements are independent. We first state them as equations and then ask how
the product relates to the divisions of the [Lambek calculus](lambek.qvr.md).

## Four theories of combination

In $\mathbf{NL}$ the product satisfies no stipulated equation. Both extensions use the same operation, so
their sum $\mathbf{LP}$ has one product and two equations. Each view carries a law into the sum. A model of
the sum thus yields a model of each summand by forgetting a law.

A converse claim would be stronger. For instance, the product $x \circ y = x$ on two elements is associative,
but a model with this product cannot acquire exchange while keeping its operation. The checker can use
the model of subsets below to refute conservativity of the extension by exchange. For association it finds a countermodel
of size two by bounded search. The Boolean operation $x \circ y = \neg(x \wedge y)$ commutes, though it fails associativity when
$x = y = 1$ and $z = 0$.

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

The unit can be added independently. Marked exchange allows a bracketed constituent to cross its sister in
either direction. A grammar that permits just one direction needs a directed postulate. The equation below
would license both. An interpretation of the bracket by the identity gives a model whenever exchange holds.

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

Write $x \leq y$ for $x \wedge y = x$. The two divisions satisfy

$$
y \leq x \backslash z \quad\Longleftrightarrow\quad x \circ y \leq z
\quad\Longleftrightarrow\quad x \leq z/y.
$$

For fixed $x$, multiplication on the left and $x \backslash {-}$ form an adjoint pair. Monotonicity and the
unit and counit inequalities suffice. For instance, if $x \circ y \leq z$, then
$y \leq x \backslash (x \circ y) \leq x \backslash z$. Conversely, if $y \leq x \backslash z$, then
$x \circ y \leq x \circ (x \backslash z) \leq z$. The other pair follows by fixing $y$.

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

The same argument applies to the unary pair $\Diamond$ and $\Box^\downarrow$. In the two-element model
below the bracket and its right adjoint both act as the identity.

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

Consider the subsets of $\{l,r\}$ with the product induced by left projection on points. If $Y$ is empty,
$X \circ Y$ is empty. Otherwise $X \circ Y = X$. Thus $X \backslash Z$ is the whole set if $X \subseteq Z$
and the empty set otherwise, while $Z/Y$ is the whole set if $Y$ is empty and $Z$ otherwise. The model
checks the two adjunctions at every assignment to the four subsets.

```qvr
family Region : Type deriving (Eq, Show)
    constructor Empty : Region
    constructor Left : Region
    constructor Right : Region
    constructor Full : Region

define intersect(a : Region, b : Region) : Region !{} =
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

define project(a : Region, b : Region) : Region !{} =
    if b == Empty then
        return Empty
    else
        return a

define left_division(a : Region, z : Region) : Region !{} =
    let common <- intersect(a, z)
    if common == a then
        return Full
    else
        return Empty

define right_division(z : Region, b : Region) : Region !{} =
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
