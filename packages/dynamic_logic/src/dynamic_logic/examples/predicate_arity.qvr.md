---
title: Comparing predicate applications
description: Two applications can name the same predicate and differ in their arguments. Formula equality distinguishes the two.
---

Does `formula_eq` treat two applications of the same predicate name as the same formula when their argument lists differ? The following test compares `p` applied to no arguments with `p` applied to the variable `x`, and it expects the comparison to return false.

```qvr
import dynamic_logic.semantics as M
import std.data as D

test "a predicate and its unary application differ" =
    expect not M.formula_eq(M.Pred("p", D.Nil), M.Pred("p", D.Cons("x", D.Nil)))
```
