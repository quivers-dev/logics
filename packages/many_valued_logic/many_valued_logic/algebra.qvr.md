---
title: "Lattice laws of the Kleene tables"
description: "Checks the equations shared by strong and weak Kleene operations and the additional lattice and order laws of the strong tables."
---

Which equations of the [strong Kleene tables](../many_valued_logic.qvr.md) survive the change to the weak
tables? Both conjunction and disjunction remain associative, commutative and idempotent. Negation remains an
involution that interchanges the two operations. But the weak tables fail absorption. We can thus interpret
the first two theories below on either set of tables, and the lattice theory only on the strong tables.

## What the tables share

```qvr
import many_valued_logic as M

#! Two semilattice operations on the same carrier.
export theory Bisemilattice
    sorts V
    operations
        meet : V, V -> V
        join : V, V -> V
    equations
        meet_assoc : meet(meet(x, y), z) = meet(x, meet(y, z))
        join_assoc : join(join(x, y), z) = join(x, join(y, z))
        meet_comm : meet(x, y) = meet(y, x)
        join_comm : join(x, y) = join(y, x)
        meet_idem : meet(x, x) = x
        join_idem : join(x, x) = x

#! An involution that interchanges the operations.
export theory Involutive
    include Bisemilattice
    operations
        neg : V -> V
    equations
        involution : neg(neg(x)) = x
        neg_meet : neg(meet(x, y)) = join(neg(x), neg(y))
        neg_join : neg(join(x, y)) = meet(neg(x), neg(y))

model Weak of Involutive
    V = M.Kleene
    meet = M.WeakKleene.conj
    join = M.WeakKleene.disj
    neg = M.WeakKleene.neg
```

## Absorption and the order

Absorption identifies the orders given by the two semilattices. In a lattice, $x \leq y$ can equivalently
be written $x \wedge y = x$ or $x \vee y = y$. Adding bounds and distributivity to the lattice with a
De Morgan involution gives a bounded De Morgan algebra. A Kleene algebra in this sense also satisfies

$$
x \wedge \neg x \leq y \vee \neg y.
$$

In the three-element chain the left side is at most the middle value and the right side at least that
value. We express the inequality as a meet equation and check it at all nine assignments.

```qvr
#! The two semilattice operations satisfy absorption.
export theory Lattice
    include Bisemilattice
    equations
        meet_absorb : meet(x, join(x, y)) = x
        join_absorb : join(x, meet(x, y)) = x

#! A bounded distributive lattice with a De Morgan involution.
export theory DeMorgan
    include Lattice + Involutive over Bisemilattice
    operations
        bottom : -> V
        top : -> V
    equations
        lower_bound : join(bottom, x) = x
        upper_bound : meet(top, x) = x
        distributivity : meet(x, join(y, z)) = join(meet(x, y), meet(x, z))

#! Every contradiction lies below every instance of excluded middle.
export theory KleeneAlgebra
    include DeMorgan
    equations
        consistency : meet(meet(x, neg(x)), join(y, neg(y))) = meet(x, neg(x))

define least() : M.Kleene !{} =
    return M.False

define greatest() : M.Kleene !{} =
    return M.True

model Strong of KleeneAlgebra
    V = M.Kleene
    bottom = least
    top = greatest
    meet = M.StrongKleene.conj
    join = M.StrongKleene.disj
    neg = M.StrongKleene.neg
```

A view from the common theory to the stronger one lets us read the same operations as a model of the
common equations. One pair of inputs suffices to distinguish the two models. Set $x$ to false
and $y$ to undefined. The strong tables give $x$ for $x \wedge (x \vee y)$, while the weak tables give
the value of $y$.

```qvr
view common : Involutive -> KleeneAlgebra
    neg => neg

model StrongCommon = reduct Strong along common

define absorption() : M.Kleene * M.Kleene !{} =
    let s <- M.StrongKleene.disj(M.False, M.Undefined)
    let w <- M.WeakKleene.disj(M.False, M.Undefined)
    let strong <- M.StrongKleene.conj(M.False, s)
    let weak <- M.WeakKleene.conj(M.False, w)
    return (strong, weak)

test "the weak operations fail absorption at false and undefined" =
    expect absorption() == (M.False, M.Undefined)
```
