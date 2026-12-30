---
title: "The Kleene values and five logics"
description: "The three Kleene values with the strong and weak operations, the strict and tolerant standards, and K3, LP, ST, TS, and Bochvar's logic as applications of one functor."
---

K3, LP, ST, TS, and Bochvar's logic can be compared directly once they are stated over the same three values. This module instantiates the parts of [`many_valued_logic.mixed`](mixed.qvr.md) at the three Kleene values, so that each logic is determined by a choice of operations and a choice of two standards. The [root module](../many_valued_logic.qvr.md) gives the sources for the five logics and relates the three-valued presentation of ST and TS to their definition over models with similarity relations.

## The Kleene values and five logics

The three values are ordered $0 < \tfrac12 < 1$, written `False`, `Undefined`, and `True`. The strong Kleene
operations are

$$
\neg x = 1 - x, \qquad x \wedge y = \min(x, y), \qquad x \vee y = \max(x, y),
$$

and they form a bounded [De Morgan algebra](https://ncatlab.org/nlab/show/De+Morgan+algebra). `StrongKleene` is ascribed `DeMorganValues`, with false as `bottom` and true as `top`, and the strict loader checks every law of that signature at every assignment. The model `Strong` in [`many_valued_logic.algebra`](algebra.qvr.md) checks the same equations for these operations as a model of a theory.

The weak Kleene operations agree with the strong ones on $\{0, 1\}$ and give $\tfrac12$ whenever an operand is $\tfrac12$. They do not form a De Morgan algebra, since absorption fails at $x = 0$, $y = \tfrac12$, where $x \wedge (x \vee y) = \tfrac12 \neq x$. The strict loader refuses an ascription of `DeMorganValues` to them for that reason, and so `WeakKleene` is ascribed only `TruthValues`.

The strict standard `Strict` designates $\{1\}$ and the tolerant standard `Tolerant` designates $\{\tfrac12, 1\}$. Writing $s$ and $t$ for the two standards and $\mathrm{Mixed}(P, C)$ for mixed consequence with premise standard $P$ and conclusion standard $C$, the logics are

$$
\mathrm{K3} = \mathrm{Mixed}(s, s), \quad \mathrm{LP} = \mathrm{Mixed}(t, t), \quad \mathrm{ST} = \mathrm{Mixed}(s, t),
\quad \mathrm{TS} = \mathrm{Mixed}(t, s)
$$

over the strong Kleene operations, and Bochvar's logic is $\mathrm{Mixed}(s, s)$ over the weak ones. `KleeneFormulas` is the propositional language over the three values, which the five logics share, and `KleeneSet` lists the values in increasing order, so the value that `valuations` gives to an unlisted atom is `False`.

```qvr
import std.data as D
import many_valued_logic.mixed as X
open X

#! The three Kleene values.
export family Kleene : Type deriving (Eq, Show)
    constructor False : Kleene
    constructor Undefined : Kleene
    constructor True : Kleene

family KleeneValue : Type = Kleene

define rank(v : Kleene) : Int !{} =
    case v
        False =>
            return 0
        Undefined =>
            return 1
        True =>
            return 2

#! The three values, in order.
export module KleeneSet : ValueSet
    export family Value : Type = KleeneValue
    export define values() : D.List[Kleene] !{} =
        return D.Cons(False, D.Cons(Undefined, D.Cons(True, D.Nil)))
    export define same_value(a : Kleene, b : Kleene) : Bool !{} =
        return a == b

#! The strong Kleene operations.
export module StrongKleene : DeMorganValues
    export family Value : Type = KleeneValue
    export define neg(a : Kleene) : Kleene !{} =
        case a
            False =>
                return True
            Undefined =>
                return Undefined
            True =>
                return False
    export define conj(a : Kleene, b : Kleene) : Kleene !{} =
        let x <- rank(a)
        let y <- rank(b)
        if x <= y then
            return a
        else
            return b
    export define disj(a : Kleene, b : Kleene) : Kleene !{} =
        let x <- rank(a)
        let y <- rank(b)
        if x >= y then
            return a
        else
            return b
    export define bottom() : Kleene !{} =
        return False
    export define top() : Kleene !{} =
        return True

#! The weak Kleene operations: an undefined operand makes the compound
#! undefined.
export module WeakKleene : TruthValues
    export family Value : Type = KleeneValue
    export define neg(a : Kleene) : Kleene !{} =
        StrongKleene.neg(a)
    export define conj(a : Kleene, b : Kleene) : Kleene !{} =
        if a == Undefined || b == Undefined then
            return Undefined
        else
            StrongKleene.conj(a, b)
    export define disj(a : Kleene, b : Kleene) : Kleene !{} =
        if a == Undefined || b == Undefined then
            return Undefined
        else
            StrongKleene.disj(a, b)

#! Only the true value.
export module Strict : Standard
    export family Value : Type = KleeneValue
    export define designated(v : Kleene) : Bool !{} =
        return v == True

#! Every value but the false one.
export module Tolerant : Standard
    export family Value : Type = KleeneValue
    export define designated(v : Kleene) : Bool !{} =
        return v != False

#! Strong Kleene logic.
export module K3 = Mixed(KleeneSet, StrongKleene, Strict, Strict)

#! The logic of paradox.
export module LP = Mixed(KleeneSet, StrongKleene, Tolerant, Tolerant)

#! Strict premises, tolerant conclusions.
export module ST = Mixed(KleeneSet, StrongKleene, Strict, Tolerant)

#! Tolerant premises, strict conclusions.
export module TS = Mixed(KleeneSet, StrongKleene, Tolerant, Strict)

#! Bochvar's logic: weak Kleene operations, strict standards.
export module Bochvar = Mixed(KleeneSet, WeakKleene, Strict, Strict)

#! The formulas the five logics share.
export module KleeneFormulas = Propositional(KleeneSet)
```

## Tests

Since the values are finite, each of the three properties below is checked at every assignment of values to its variables, of which the first two properties have nine and the third has 27. The properties state that (i) the weak operations agree with the strong ones wherever no operand is undefined; (ii) the strong conjunction and disjunction are the minimum and maximum in the order; and (iii) the strong operations satisfy the eight laws of `DeMorganValues`.

The final test checks that absorption fails for the weak operations at $x = 0$, $y = \tfrac12$.

```qvr
define agree(a : Kleene, b : Kleene) : Bool !{} =
    let defined = a != Undefined && b != Undefined
    let wc <- WeakKleene.conj(a, b)
    let sc <- StrongKleene.conj(a, b)
    let wd <- WeakKleene.disj(a, b)
    let sd <- StrongKleene.disj(a, b)
    return (not defined) || (wc == sc && wd == sd)

define ordered(a : Kleene, b : Kleene) : Bool !{} =
    let x <- rank(a)
    let y <- rank(b)
    let c <- StrongKleene.conj(a, b)
    let d <- StrongKleene.disj(a, b)
    let low <- rank(c)
    let high <- rank(d)
    let minimum = (x <= y && low == x) || (y <= x && low == y)
    let maximum = (x >= y && high == x) || (y >= x && high == y)
    return minimum && maximum

define de_morgan(a : Kleene, b : Kleene) : Bool !{} =
    let n <- StrongKleene.neg(a)
    let nn <- StrongKleene.neg(n)
    let c <- StrongKleene.conj(a, b)
    let nc <- StrongKleene.neg(c)
    let nb <- StrongKleene.neg(b)
    let d <- StrongKleene.disj(n, nb)
    let swapped <- StrongKleene.conj(b, a)
    let ab <- StrongKleene.disj(a, b)
    let absorbed <- StrongKleene.conj(a, ab)
    return nn == a && nc == d && c == swapped && absorbed == a

define bounded_distributive(a : Kleene, b : Kleene, c : Kleene) : Bool !{} =
    let four <- de_morgan(a, b)
    let ab <- StrongKleene.conj(a, b)
    let ab_c <- StrongKleene.conj(ab, c)
    let bc <- StrongKleene.conj(b, c)
    let a_bc <- StrongKleene.conj(a, bc)
    let b_or_c <- StrongKleene.disj(b, c)
    let spread <- StrongKleene.conj(a, b_or_c)
    let ac <- StrongKleene.conj(a, c)
    let joined <- StrongKleene.disj(ab, ac)
    let low <- StrongKleene.bottom()
    let high <- StrongKleene.top()
    let above_low <- StrongKleene.disj(low, a)
    let below_high <- StrongKleene.conj(high, a)
    return four && ab_c == a_bc && spread == joined && above_low == a && below_high == a

define weak_absorption_fails() : Bool !{} =
    let d <- WeakKleene.disj(False, Undefined)
    let c <- WeakKleene.conj(False, d)
    return c == Undefined

property "the weak operations agree with the strong ones on defined values" forall (a : Kleene, b : Kleene) =
    expect agree(a, b)

property "the strong operations are the minimum and maximum" forall (a : Kleene, b : Kleene) =
    expect ordered(a, b)

property "the strong operations form a De Morgan algebra" forall (a : Kleene, b : Kleene, c : Kleene) =
    expect bounded_distributive(a, b, c)

test "absorption fails for the weak operations" =
    expect weak_absorption_fails()
```
