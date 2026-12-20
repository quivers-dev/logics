---
title: Comparing predicate applications
description: Two applications can name the same predicate and differ in their arguments. Formula equality distinguishes the two.
---

Two applications can name the same predicate and differ in their arguments. Formula equality distinguishes the two.

```qvr
import dynamic_logic.semantics as M
import std.data as D

test "a predicate and its unary application differ" =
    expect not M.formula_eq(M.Pred("p", D.Nil), M.Pred("p", D.Cons("x", D.Nil)))
```
