---
title: "Lattice laws of the Kleene tables"
description: "Checks the equations shared by strong and weak Kleene operations and the additional lattice and order laws of the strong tables."
---

Some equations of the [strong Kleene tables](kleene.qvr.md) survive the change to the weak tables and some do not. Both conjunction and disjunction remain associative, commutative and idempotent, and negation remains an involution that interchanges the two operations. But the weak tables fail absorption. Thus the first two theories below can be interpreted on either set of tables, and the lattice theory only on the strong tables.

The module states each set of equations as a QVR theory and each interpretation as a model. A model declaration asserts that its operations satisfy every equation of its theory. Over the three Kleene values, the strict loader `quivers.dsl.load` checks each equation at every assignment of values to its variables, and the host checks of the package load this module with it. The command-line runner does not perform this check, and so `qvr test` alone does not establish the equations for a model.

## What the tables share

`Bisemilattice` has two operations, each associative, commutative and idempotent, with no law that relates them. `Involutive` adds a unary operation that is its own inverse and satisfies both De Morgan laws. The model `Weak` interprets `Involutive` by the weak Kleene operations.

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

Absorption identifies the orders given by the two semilattices: in a lattice, $x \leq y$ can equivalently be written $x \wedge y = x$ or $x \vee y = y$. `Lattice` adds the two absorption laws to `Bisemilattice`. `DeMorgan` combines `Lattice` and `Involutive` over their common part and adds a least element, a greatest element and distributivity, which gives a bounded De Morgan algebra. A Kleene algebra, in the lattice-theoretic sense of the term, is a De Morgan algebra that also satisfies

$$
x \wedge \neg x \leq y \vee \neg y.
$$

In the three-element chain the left side is at most the middle value and the right side is at least that value. `KleeneAlgebra` states the inequality as the meet equation `consistency`, and the model `Strong` is checked against it at all nine assignments of values to $x$ and $y$.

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

The view `common` from `Involutive` to `KleeneAlgebra` gives the reduct `StrongCommon`, which reads the strong operations as a model of the common equations. Both sets of tables are thus models of `Involutive`, and only the strong tables are a model of `Lattice`.

One pair of inputs suffices to distinguish the two models with respect to absorption. With $x$ false and $y$ undefined, the strong tables give $x$ for $x \wedge (x \vee y)$, while the weak tables give the value of $y$. The following test checks both values.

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
