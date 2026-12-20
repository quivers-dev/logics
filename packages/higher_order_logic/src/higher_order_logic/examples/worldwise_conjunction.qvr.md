---
title: Conjunction across two possible worlds
description: Two propositions hold in different worlds. Their pointwise conjunction is false in both.
---

Two propositions hold in different worlds. Their pointwise conjunction is false in both.

```qvr
import higher_order_logic.denotations as H
import std.data as D

define same(a : Bool, b : Bool) : Bool !{} =
    return a == b

define disjoint() : Bool !{} =
    let truth <- H.pointwise(H.Conjunction, D.Cons(true, D.Cons(false, D.Nil)), D.Cons(false, D.Cons(true, D.Nil)))
    D.List.eq[Bool](same, truth, D.Cons(false, D.Cons(false, D.Nil)))

test "disjoint propositions have an empty intersection" =
    expect disjoint()
```
