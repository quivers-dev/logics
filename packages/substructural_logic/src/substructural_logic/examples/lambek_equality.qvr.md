---
title: Comparing categories with reversed arguments
description: The syntactic equality operation distinguishes the two divisions, so changing the direction of a slash changes a formula.
---

Equality of Lambek formulas should distinguish a category that seeks its argument on the left from one that seeks it on the right. The following test builds $b \backslash a$ and $a / b$ from the same atoms in the plain mode, and it expects `LambekFormulas.same_formula` of `substructural_logic.sequent_logics` to return false for the pair.

```qvr
# LambekFormulas is the language of formulas that the sequent calculi of
# substructural_logic.sequents read; that module's head says why those calculi remain beside the
# deductions of substructural_logic.calculi.
import substructural_logic.sequent_logics as L

test "left and right division are distinct" =
    let a = L.Atom("a")
    let b = L.Atom("b")
    expect not L.LambekFormulas.same_formula(L.Slash(L.Leftward, L.Plain, a, b), L.Slash(L.Rightward, L.Plain, a, b))
```
