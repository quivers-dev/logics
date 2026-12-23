---
title: Conjunction across two possible worlds
description: Two propositions hold in different worlds. Their pointwise conjunction is false in both.
---

Conjunction in an intensional model is computed at each world separately, so two propositions that are true at different worlds have a conjunction that is true at neither. A proposition over two worlds is a list of two truth values, and `pointwise` with `Conjunction` combines two such lists world by world and returns the result inside `D.Ok`. In the following test, the first proposition is true only at the first world and the second only at the second, so the expected conjunction is false at both.

```qvr
import higher_order_logic.denotations as H
import std.data as D

define same(a : Bool, b : Bool) : Bool !{} =
    return a == b

define disjoint() : Bool !{} =
    let truth <- H.pointwise(H.Conjunction, D.Cons(true, D.Cons(false, D.Nil)), D.Cons(false, D.Cons(true, D.Nil)))
    case truth
        D.Ok(xs) =>
            D.List.eq[Bool](same, xs, D.Cons(false, D.Cons(false, D.Nil)))
        D.Err(_) =>
            return false

test "disjoint propositions have an empty intersection" =
    expect disjoint()
```
