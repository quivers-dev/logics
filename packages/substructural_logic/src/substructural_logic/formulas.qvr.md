---
title: "Multimodal Lambek formulas"
description: "The formulas of the multimodal Lambek calculi, with modes and directions as data, in a module without deductions."
---

The [calculi](calculi.qvr.md) share one syntax of formulas, in which the direction of a division and the mode of a connective are data and vary independently. `Slash(d, m, a, b)` is $a /_m b$ when $d$ is `Rightward` and $b \backslash_m a$ when $d$ is `Leftward`, with the result first and the argument second. A mode is plain or named by a string, and since modes are data of the formulas and of the antecedents, one rule serves every mode. The rule that eliminates a division, for instance, requires the division to have the mode of the fork that joins the functor and its argument.

```qvr
#! The multimodal Lambek formulas, with modes and directions as sorts of their own.
export syntax Lambek
    sorts
        Formula : object
        Mode : object
        Direction : object
        Name : data
    constructors
        Plain : Mode
        Named : Name -> Mode
        Leftward : Direction
        Rightward : Direction
        Atom : Name -> Formula
        Slash : Direction, Mode, Formula, Formula -> Formula
        Times : Mode, Formula, Formula -> Formula
        Diamond : Mode, Formula -> Formula
        Box : Mode, Formula -> Formula
        One : Formula
        Meet : Formula, Formula -> Formula
        Join : Formula, Formula -> Formula

deriving (Fold) for Lambek.Formula

export family Formula : Type = Lambek.Formula
export family Mode : Type = Lambek.Mode
export family Direction : Type = Lambek.Direction
```
