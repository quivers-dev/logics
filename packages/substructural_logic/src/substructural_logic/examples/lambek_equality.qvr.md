---
title: Comparing categories with reversed arguments
description: The syntactic equality operation distinguishes the two divisions, so changing the direction of a slash changes a formula.
---

Equality of Lambek formulas should distinguish a category that seeks its argument on the left from one that seeks it on the right. The following test builds $b \backslash a$ and $a / b$ from the same atoms in the plain mode, and it expects `LambekFormulas.same_formula` to return false for the pair.

```qvr
import substructural_logic.lambek as L

test "left and right division are distinct" =
    let a = L.Atom("a")
    let b = L.Atom("b")
    expect not L.LambekFormulas.same_formula(L.Slash(L.Leftward, L.Plain, a, b), L.Slash(L.Rightward, L.Plain, a, b))
```
