---
title: "Typed context updates"
description: "Chains updates whose input and output states differ in type, so reading a referent before its introduction fails to type-check."
---

A context update takes a state and returns a value with a successor state. In
many semantic theories the two states differ in kind: introducing a referent
or asking a question makes available something that was not available before,
and an expression that depends on it is interpretable only afterwards. This
module records the difference in the types of updates, so that an update
that needs a referent cannot be composed with a state that lacks one.

An update from states of type $\sigma$ to states of type $\sigma'$ that
returns a value of type $\alpha$ has the type

$$\mathcal{U}(\sigma, \sigma', \alpha) = \sigma \to \alpha \times \sigma'.$$

This is the state monad of the [dynamic
meanings](https://github.com/quivers-dev/semantics/blob/main/packages/pds_terms/pds_terms/state.qvr.md)
in `pds_terms`, without the probability monad and with separate types
for the two states. [Atkey (2009)](https://doi.org/10.1017/S095679680900728X)
calls such structures *parameterised monads*.

## Composing updates

Two updates compose when the successor type of the first is the input type of
the second. The second may depend on the value the first returns, so it is
given as a function $k$ from that value to an update:

$$(u \mathbin{;} k)(s) = k(a)(s'), \quad\text{where } u(s) = (a, s').$$

This is `then_with`. `map_value` applies a function to the returned value and
leaves the successor state alone. Composition is associative,

$$(u \mathbin{;} k) \mathbin{;} l = u \mathbin{;} (\lambda a.\ k(a) \mathbin{;} l),$$

so the meaning of a discourse does not depend on how its updates are grouped,
whatever the types of the intermediate states: if $u(s) = (a, s')$ and
$k(a)(s') = (b, s'')$, then both sides take $s$ to $l(b)(s'')$. Nothing in the definitions restricts what a state contains:
it can be a set of worlds, a law, or a record specific to a grammar.

```qvr
#! A returned value and the state that would be available to the next update.
export family Outcome[Value : Type, State : Type] : Type
    constructor Updated : Value * State -> Outcome[Value, State]

#! A transition from one typed state to another with a returned value.
export family Update[Before : Type, After : Type, Value : Type] : Type = Before -> Outcome[Value, After] !{}

#! Interpret the result of an update while retaining its successor state.
export define map_value[Before : Type, After : Type, A : Type, B : Type](
    step : Update[Before, After, A], read : A -> B !{},
) : Update[Before, After, B] !{} =
    return state -> run(state)
where
    define run(state : Before) : Outcome[B, After] !{} =
        let first <- step(state)
        let Updated(value, after) = first
        let interpreted <- read(value)
        return Updated(interpreted, after)

#! Choose the next update using the first value and run it on the successor state.
export define then_with[Before : Type, Middle : Type, After : Type, A : Type, B : Type](
    first : Update[Before, Middle, A], next : A -> Update[Middle, After, B] !{},
) : Update[Before, After, B] !{} =
    return state -> run(state)
where
    define run(state : Before) : Outcome[B, After] !{} =
        let result <- first(state)
        let Updated(value, middle) = result
        let continuation <- next(value)
        continuation(middle)
```

## Example

In the example, the first update introduces a referent, and so takes an empty
context to one with a referent. The second compares that referent with the
name returned by the first and records whether they agree. Running the second
on the empty context would be a type error.

```qvr
family Empty : Type
    constructor EmptyContext : Empty

family WithReferent : Type
    constructor Referent : String -> WithReferent

family Checked : Type
    constructor CheckedReferent : String * Bool -> Checked

define add_referent(context : Empty) : Outcome[String, WithReferent] !{} =
    return Updated("Ada", Referent("Ada"))

define read_referent(expected : String) : Update[WithReferent, Checked, Bool] !{} =
    return context -> identify(context)
where
    define identify(context : WithReferent) : Outcome[Bool, Checked] !{} =
        let Referent(name) = context
        let same = name == expected
        return Updated(same, CheckedReferent(name, same))

define sample() : Bool !{} =
    let result <- then_with[Empty, WithReferent, Checked, String, Bool](add_referent, read_referent)
    let after <- result(EmptyContext)
    let Updated(resolved, CheckedReferent(_, retained)) = after
    return resolved && retained
```

```qvr example
expect sample() == true
```

## References

- Atkey, R. (2009). Parameterised notions of computation. *Journal of Functional Programming*, 19(3–4), 335–376. [doi:10.1017/S095679680900728X](https://doi.org/10.1017/S095679680900728X)
