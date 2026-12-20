---
title: Comparing categories with reversed arguments
description: The syntactic equality operation distinguishes the two divisions, so changing the direction of a slash changes a formula.
---

The syntactic equality operation distinguishes the two divisions, so changing the direction of a slash changes a formula.

```qvr
import substructural_logic.lambek as L

test "left and right division are distinct" =
    let a = L.Atom("a")
    let b = L.Atom("b")
    expect not L.LambekFormulas.same_formula(L.Slash(L.Leftward, L.Plain, a, b), L.Slash(L.Rightward, L.Plain, a, b))
```
