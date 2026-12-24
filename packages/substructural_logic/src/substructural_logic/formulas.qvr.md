---
title: "Multimodal Lambek formulas"
description: "The formulas of the multimodal Lambek calculi, with modes and directions as data, in a module without deductions."
---

`Slash(d, m, a, b)` is $a /_m b$ when $d$ is `Rightward` and $b \backslash_m a$ when $d$ is `Leftward`, with the result first and the argument second. A mode is plain or named by a string, and modes are data of the formulas and of the antecedents, so one rule serves every mode.

```qvr
export family Mode : Type deriving (Eq, Show)
    constructor Plain : Mode
    constructor Named : String -> Mode

export family Direction : Type deriving (Eq, Show)
    constructor Leftward : Direction
    constructor Rightward : Direction

# The formulas are a family and not a syntax.
export family Formula : Type deriving (Eq, Show, Fold)
    constructor Atom : String -> Formula
    constructor Slash : Direction * Mode * Formula * Formula -> Formula
    constructor Times : Mode * Formula * Formula -> Formula
    constructor Diamond : Mode * Formula -> Formula
    constructor Box : Mode * Formula -> Formula
    constructor One : Formula
    constructor Meet : Formula * Formula -> Formula
    constructor Join : Formula * Formula -> Formula
```
