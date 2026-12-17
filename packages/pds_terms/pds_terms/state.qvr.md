---
title: "Meanings that read and update a state"
description: "State-passing probabilistic meanings as terms, with the unit and a lifting that lets ordinary combinators thread the discourse state."
---

In a [dynamic semantics](https://plato.stanford.edu/entries/dynamic-semantics/)
a sentence changes the context in which later sentences are interpreted.
Assertions add to a common ground, questions are added to the questions
under discussion, and a lexical item may read what the context makes
available. In a probabilistic dynamic semantics, the change is uncertain, so
a meaning returns a probability distribution over values and successor states
([Grove & White, 2025](https://doi.org/10.1007/s11050-025-09244-9)).

This module represents such meanings in the [term language](../pds_terms.qvr.md)
as functions from a state to a law over pairs of a value and a state,

$$\mathcal{M}(\alpha) = \sigma \to \mathsf{P}(\alpha \times \sigma),$$

the [state monad transformer](https://en.wikipedia.org/wiki/Monad_transformer)
applied to a probability monad. It gives the unit of $\mathcal{M}$ and the
lifting of a closed combinator, so that a grammar whose rules are
interpreted by ordinary lambda terms (application, composition, and the
like) can combine stateful meanings without writing the threading of the
state itself.

## The unit

A meaning that only returns a value $v$ leaves the state $s$ alone and puts
all its mass on $\langle v, s\rangle$:

$$\mathrm{pure}(v) = \lambda s.\ \eta\,\langle v, s\rangle.$$

Since the abstraction over $s$ is a new binder, $v$ is weakened by one under
it.

```qvr
import pds_terms as M

#! The meaning that returns `value` and keeps the state: λs. η⟨value, s⟩.
export define pure(value : M.Term) : M.Term !{} =
    let raised <- M.shift(value, 1, 0)
    let state = (M.Variable(0) : M.Term)
    return (M.unary("lam", (M.unary("ret", (M.binary("pair", raised, state) : M.Term)) : M.Term)) : M.Term)
```

```qvr example
expect pure(M.con("jo")) == M.unary("lam", M.unary("ret", M.binary("pair", M.con("jo"), M.Variable(0))))
expect pure(M.Variable(0)) == M.unary("lam", M.unary("ret", M.binary("pair", M.Variable(1), M.Variable(0))))
```

## Lifted application

Given a stateful function $F : \mathcal{M}(\alpha \to \beta)$ and a stateful
argument $A : \mathcal{M}(\alpha)$, their lifted application runs $F$ on the
input state, runs $A$ on the state $F$ returns, and applies the first value
to the second:

$$F \circledast A = \lambda s.\ F\,s \mathbin{>\!\!>\!\!=} \lambda p.\ A\,(\pi_2 p) \mathbin{>\!\!>\!\!=} \lambda q.\ \eta\,\langle (\pi_1 p)(\pi_1 q), \pi_2 q\rangle.$$

The state thus passes through the function's meaning before the
argument's. When a combinator is lifted by `pure` and applied in this way
to the meanings of two constituents in surface order, the state flows from
left to right through the sentence, whichever constituent is the functor.

```qvr
define lift_apply(function : M.Term, argument : M.Term) : M.Term !{} =
    let raised_function <- M.shift(function, 1, 0)
    let raised_argument <- M.shift(argument, 2, 0)
    let first = (M.Variable(1) : M.Term)
    let second = (M.Variable(0) : M.Term)
    let request = (M.binary("app", raised_function, second) : M.Term)
    let argument_request = (M.binary("app", raised_argument, (M.unary("snd", second) : M.Term)) : M.Term)
    let value = (M.binary("app", (M.unary("fst", first) : M.Term), (M.unary("fst", second) : M.Term)) : M.Term)
    let result = (M.unary("ret", (M.binary("pair", value, (M.unary("snd", second) : M.Term)) : M.Term)) : M.Term)
    let body = (M.binary("bind", request, (M.binary("bind", argument_request, result) : M.Term)) : M.Term)
    return (M.unary("lam", body) : M.Term)
```

The variables in `lift_apply` are counted from the inside. In
`argument_request`, index 0 is $p$, the pair returned by $F$; inside
`result`, index 1 is $p$ and index 0 is $q$. The argument is weakened by two
because it is used under the binders for $s$ and $p$.

## Joining two meanings

`join(c, l, r)` combines the meanings $l$ and $r$ of two adjacent
constituents by a closed combinator $c$, such as forward application
$\lambda f x.\ f\,x$. In general it is
$(\mathrm{pure}(c) \circledast l) \circledast r$, normalized. One case is
common enough to build directly. Suppose that each meaning returns the state
it receives, so that $l = \lambda s.\ \eta\,\langle v_l, s\rangle$ and
$r = \lambda s.\ \eta\,\langle v_r, s\rangle$, where $v_l$ and $v_r$ may
themselves mention $s$. Two uses of the left unit law and the projections
then give

$$(\mathrm{pure}(c) \circledast l) \circledast r \leadsto
\lambda s.\ \eta\,\langle c\,v_l\,v_r,\ s\rangle,$$

and `join` normalizes $c\,v_l\,v_r$ under the shared state binder without
introducing any bind. Meanings that change the state go through lifted
application.

```qvr
define pure_value(meaning : M.Term) : Bool * M.Term !{} =
    let abstraction <- M.unary_of(meaning, "lam")
    let returned <- M.unary_of(abstraction[1], "ret")
    let pair <- M.binary_of(returned[1], "pair")
    let kept <- M.is_var(pair[2], 0)
    return (abstraction[0] && returned[0] && pair[0] && kept, pair[1])

#! Combine the meanings `left` and `right` of adjacent constituents by the
#! closed combinator `combinator`, threading the state from left to right.
export define join(combinator : M.Term, left : M.Term, right : M.Term) : M.Term !{} =
    let left_value <- pure_value(left)
    let right_value <- pure_value(right)
    if left_value[0] && right_value[0] then
        let applied = (M.binary("app", (M.binary("app", combinator, left_value[1]) : M.Term), right_value[1]) : M.Term)
        let value <- M.normalize(applied)
        let state = (M.Variable(0) : M.Term)
        return (M.unary("lam", (M.unary("ret", (M.binary("pair", value, state) : M.Term)) : M.Term)) : M.Term)
    else
        let lifted <- pure(combinator)
        let partial <- lift_apply(lifted, left)
        let applied <- lift_apply(partial, right)
        M.normalize(applied)
```

Joining *sleeps* and *jo* by backward application
$\lambda x f.\ f\,x$ (with *jo* on the left) gives the pure meaning of
$\mathit{sleeps}\ \mathit{jo}$:

```qvr
define backward() : M.Term !{} =
    return M.unary("lam", M.unary("lam", M.binary("app", M.Variable(0), M.Variable(1))))

define jo_sleeps() : M.Term !{} =
    let jo <- pure(M.con("jo"))
    let sleeps <- pure(M.con("sleeps"))
    let combinator <- backward()
    join(combinator, jo, sleeps)
```

```qvr example
expect jo_sleeps() == M.unary("lam", M.unary("ret", M.binary("pair", M.binary("app", M.con("sleeps"), M.con("jo")), M.Variable(0))))
```

A meaning can read its state without changing it. Suppose *it* denotes the
value of the field `topic` of the input state,
$\lambda s.\ \eta\,\langle \mathsf{lookup}(\mathit{topic}, s), s\rangle$.
Joining it with *sleeps* gives a meaning that reads the field of the state it
receives:

```qvr
define it_sleeps() : M.Term !{} =
    let read = (M.binary("lookup", M.con("topic"), M.Variable(0)) : M.Term)
    let it = (M.unary("lam", M.unary("ret", M.binary("pair", read, M.Variable(0)))) : M.Term)
    let sleeps <- pure(M.con("sleeps"))
    let combinator <- backward()
    join(combinator, it, sleeps)
```

```qvr example
expect it_sleeps() == M.unary("lam", M.unary("ret", M.binary("pair", M.binary("app", M.con("sleeps"), M.binary("lookup", M.con("topic"), M.Variable(0))), M.Variable(0))))
```

A name can instead make its referent the topic for what follows,
$\lambda s.\ \eta\,\langle \mathit{jo},
\mathsf{update}(\langle \mathit{topic}, \mathit{jo}\rangle, s)\rangle$. This
meaning changes the state, so its join with *sleeps* goes through lifted
application, and the result passes on the updated state:

```qvr
define topic_update(state : M.Term) : M.Term !{} =
    let entry = (M.binary("pair", M.con("topic"), M.con("jo")) : M.Term)
    return (M.binary("update", entry, state) : M.Term)

define topical_jo_sleeps() : M.Term !{} =
    let updated <- topic_update(M.Variable(0))
    let jo = (M.unary("lam", M.unary("ret", M.binary("pair", M.con("jo"), updated))) : M.Term)
    let sleeps <- pure(M.con("sleeps"))
    let combinator <- backward()
    join(combinator, jo, sleeps)
```

```qvr example
let updated = topic_update(M.Variable(0))
expect topical_jo_sleeps() == M.unary("lam", M.unary("ret", M.binary("pair", M.binary("app", M.con("sleeps"), M.con("jo")), updated)))
```

The [standard reductions](reductions.qvr.md#record-fields) then let a later
*it* read the value that the name wrote.

## References

- Grove, J., & White, A. S. (2025). Factivity, presupposition projection, and the role of discrete knowledge in gradient inference judgments. *Natural Language Semantics*, 34(1), 1–45. [doi:10.1007/s11050-025-09244-9](https://doi.org/10.1007/s11050-025-09244-9)
