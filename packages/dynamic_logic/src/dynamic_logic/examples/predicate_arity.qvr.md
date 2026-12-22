---
title: Comparing predicate applications
description: Two applications can name the same predicate and differ in their arguments. Formula equality distinguishes the two.
---

`formula_eq` should distinguish two applications of the same predicate name whose argument lists differ. The following test compares `p` applied to no arguments with `p` applied to the variable `x`, and it expects the comparison to return false.

```qvr
import dynamic_logic.semantics as M
import std.data as D

test "a predicate and its unary application differ" =
    expect not M.formula_eq(M.Pred("p", M.NoVars), M.Pred("p", M.More("x", M.NoVars)))
```
