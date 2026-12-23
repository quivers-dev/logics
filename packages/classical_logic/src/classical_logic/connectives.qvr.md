---
title: Boolean connectives
description: The Boolean operations shared by classical propositional and first-order evaluation.
---

The two languages of classical logic evaluate the same connectives, and the equations on which their evaluators rely should be stated and checked in one place. The classical connectives satisfy a small set of equations, under which conjunction and disjunction are dual. Conjunction and disjunction are each an associative, commutative and idempotent operation on the truth values, and they differ in which value is the unit and which is absorbing: true is the unit of conjunction and false absorbs it, while false is the unit of disjunction and true absorbs it. This module states those equations as two theories, checks them in the two-element model and expresses the duality as a view.

The fence below defines two theories, a view between them, six operations on `Bool` and two models. `BoundedMeet` is the theory of one such operation `meet` with a unit `top` and an absorbing element `bottom`. `BooleanConnectives` includes it and adds `join`, `neg` and the equations of a Boolean algebra: the corresponding laws for `join`, distributivity of `meet` over `join`, the two complement laws and involution. The view `disjunction` interprets `BoundedMeet` in `BooleanConnectives` by sending `meet` to `join` and exchanging `top` and `bottom`. The image of each `BoundedMeet` equation under the view is one of the `join` equations of `BooleanConnectives`, which is the obligation the loader establishes before it accepts the view.

The exported operations `truth`, `falsity`, `both`, `either`, `negate` and `implies` are total functions on `Bool` with the empty effect row, where `implies(x, y)` is `either(negate(x), y)`.

The model `Two` interprets `BooleanConnectives` in `Bool` by these operations. Since the carrier is finite, the loader `quivers.dsl.load` checks every equation of the theory at every assignment of Boolean values, and it rejects the module if one fails. `DisjunctiveTwo` is the reduct of `Two` along `disjunction`, so it is a model of `BoundedMeet` in which `meet` is `either`, the unit is false and the absorbing element is true. Neither the view nor the two models is exported.

```qvr
export theory BoundedMeet
    sorts V
    operations
        meet : V, V -> V
        bottom : -> V
        top : -> V
    equations
        meet_associative : meet(meet(x, y), z) = meet(x, meet(y, z))
        meet_commutative : meet(x, y) = meet(y, x)
        meet_idempotent : meet(x, x) = x
        meet_unit : meet(top, x) = x
        meet_absorbing : meet(bottom, x) = bottom

export theory BooleanConnectives
    include BoundedMeet
    operations
        join : V, V -> V
        neg : V -> V
    equations
        join_associative : join(join(x, y), z) = join(x, join(y, z))
        join_commutative : join(x, y) = join(y, x)
        join_idempotent : join(x, x) = x
        join_unit : join(bottom, x) = x
        join_absorbing : join(top, x) = top
        distributive : meet(x, join(y, z)) = join(meet(x, y), meet(x, z))
        complement_meet : meet(x, neg(x)) = bottom
        complement_join : join(x, neg(x)) = top
        involution : neg(neg(x)) = x

view disjunction : BoundedMeet -> BooleanConnectives
    meet => join
    bottom => top
    top => bottom

export define truth() : Bool !{} =
    return true

export define falsity() : Bool !{} =
    return false

export define both(x : Bool, y : Bool) : Bool !{} =
    return x && y

export define either(x : Bool, y : Bool) : Bool !{} =
    return x || y

export define negate(x : Bool) : Bool !{} =
    return not x

export define implies(x : Bool, y : Bool) : Bool !{} =
    let not_x <- negate(x)
    either(not_x, y)

model Two of BooleanConnectives
    V = Bool
    meet = both
    join = either
    neg = negate
    bottom = falsity
    top = truth

model DisjunctiveTwo = reduct Two along disjunction
```

[`classical_logic.propositional`](propositional.qvr.md) and [`classical_logic.first_order`](first_order.qvr.md) both evaluate their connectives by calling the operations above, so the equations checked for `Two` hold of the connectives of both languages. The host check `checks/test_connectives.py` confirms that the loader checks the model and constructs the view and both models. The command-line runner does not check a model against its theory, and so `qvr test` alone does not establish the equations.
