---
title: Boolean connectives
description: The Boolean operations shared by classical propositional and first-order evaluation.
---

Conjunction and disjunction each give a commutative, associative, idempotent operation on truth values. They exchange the roles of truth and falsity. The view `disjunction` expresses this duality by interpreting the equations of `BoundedMeet` in `BooleanConnectives` with join in place of meet. The reduct of the two-element model along this view thus has false as its unit and true as its absorbing element.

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

The two classical evaluators call these same operations. The model checks their equations at every assignment of Boolean values.
