---
title: "Combinators of categorial composition"
description: "Application and composition combinators as closed lambda terms, plus type raising and a combination step for state-passing meanings."
---

In a categorial grammar each rule of syntactic combination has a fixed
semantic counterpart. Forward application combines $X/Y$ with $Y$ and
applies the first meaning to the second; composition combines $X/Y$ with
$Y/Z$ and composes the two meanings; type raising turns an argument into a
function over functions that take it
([Steedman, 2000](https://doi.org/10.7551/mitpress/6591.001.0001)). Each
counterpart is a closed lambda term, a [combinator](https://en.wikipedia.org/wiki/Combinatory_logic),
and the meaning of a derivation is obtained by applying the combinator of
each step to the meanings of its daughters.

This module gives the combinators of application and composition as terms
of [`pds_terms`](https://github.com/quivers-dev/semantics/blob/main/packages/pds_terms/pds_terms.qvr.md),
together with term-level raising and composition. It also gives `combine`,
which applies a combinator to two [state-passing
meanings](https://github.com/quivers-dev/semantics/blob/main/packages/pds_terms/pds_terms/state.qvr.md)
and counts the forward and backward steps of the derivation. A [rule
weighting](categorial_semantics/weights.qvr.md) scores those counts, and
[`categorial_semantics.types`](categorial_semantics/types.qvr.md) gives the
semantic type of each category.

## The combinators

With de Bruijn indices, $\lambda f.\,\lambda x.\,f\,x$ is
$\lambda.\lambda.\,1\,0$. Each combinator takes the meaning of the left
daughter first and the right daughter second, so the backward combinators
take the argument first. If $\llbracket\alpha\rrbracket$ and
$\llbracket\beta\rrbracket$ are the meanings of adjacent constituents and
$\mathbf{c}$ is the combinator of the rule that joins them, then the meaning
of the result is

$$\llbracket \alpha\ \beta \rrbracket = \mathbf{c}\ \llbracket\alpha\rrbracket\ \llbracket\beta\rrbracket.$$

| Combinator | Rule | Term |
| --- | --- | --- |
| `forward_apply` | $X/Y \quad Y \Rightarrow X$ | $\lambda f\,x.\ f\,x$ |
| `backward_apply` | $Y \quad X\backslash Y \Rightarrow X$ | $\lambda x\,f.\ f\,x$ |
| `forward_compose` | $X/Y \quad Y/Z \Rightarrow X/Z$ | $\lambda f\,g\,z.\ f\,(g\,z)$ |
| `backward_compose` | $Y\backslash Z \quad X\backslash Y \Rightarrow X\backslash Z$ | $\lambda g\,f\,z.\ f\,(g\,z)$ |

```qvr
import pds_terms as M
import pds_terms.state as State

#! Forward application, λf x. f x.
export define forward_apply() : M.Term !{} =
    return M.unary("lam", M.unary("lam", M.binary("app", M.Variable(1), M.Variable(0))))

#! Backward application, λx f. f x.
export define backward_apply() : M.Term !{} =
    return M.unary("lam", M.unary("lam", M.binary("app", M.Variable(0), M.Variable(1))))

#! Forward composition, λf g z. f (g z).
export define forward_compose() : M.Term !{} =
    let result = M.binary("app", M.Variable(2), M.binary("app", M.Variable(1), M.Variable(0)))
    return M.unary("lam", M.unary("lam", M.unary("lam", result)))

#! Backward composition, λg f z. f (g z).
export define backward_compose() : M.Term !{} =
    let result = M.binary("app", M.Variable(1), M.binary("app", M.Variable(2), M.Variable(0)))
    return M.unary("lam", M.unary("lam", M.unary("lam", result)))
```

Applying a combinator to two constants and normalizing contracts its
abstractions. Both composition rules, for instance, give the property
$\lambda z.\ \mathit{not}\,(\mathit{sleeps}\,z)$ for *not* and *sleeps*, with
the daughters in opposite orders:

```qvr
define applied(combinator : M.Term, left : M.Term, right : M.Term) : M.Term !{} =
    M.normalize(M.binary("app", M.binary("app", combinator, left), right))

define composed_negation() : M.Term !{} =
    let combinator <- forward_compose()
    applied(combinator, M.con("not"), M.con("sleeps"))

define backward_composed_negation() : M.Term !{} =
    let combinator <- backward_compose()
    applied(combinator, M.con("sleeps"), M.con("not"))
```

```qvr example
let forward = forward_apply()
let backward = backward_apply()
let property = M.unary("lam", M.binary("app", M.con("not"), M.binary("app", M.con("sleeps"), M.Variable(0))))
expect applied(forward, M.con("sleeps"), M.con("jo")) == M.binary("app", M.con("sleeps"), M.con("jo"))
expect applied(backward, M.con("jo"), M.con("sleeps")) == M.binary("app", M.con("sleeps"), M.con("jo"))
expect composed_negation() == property
expect backward_composed_negation() == property
```

## Raising and composing terms

A grammar that builds lexical meanings may need to raise or compose terms
directly rather than through a combinator applied to a meaning. `raise`
turns $a$ into $\lambda f.\ f\,a$; `compose` builds
$\lambda z.\ f\,(g\,z)$ from $f$ and $g$; and `compose_twice` builds
$\lambda y\,z.\ f\,(g\,y\,z)$, the composition with a two-place function
used by generalized composition ($\mathbf{B}^2$). Each operation weakens its
operands past the binders it introduces, so that a free variable of an
operand is not captured.

```qvr
define app(function : M.Term, argument : M.Term) : M.Term !{} =
    return (M.binary("app", function, argument) : M.Term)

#! The type raising of `term`, λf. f term.
export define raise(term : M.Term) : M.Term !{} =
    let child <- M.weaken(term)
    let body <- app((M.Variable(0) : M.Term), child)
    return (M.unary("lam", body) : M.Term)

#! The composition of `outer` after `inner`, λz. outer (inner z).
export define compose(outer : M.Term, inner : M.Term) : M.Term !{} =
    let f <- M.weaken(outer)
    let g <- M.weaken(inner)
    let argument <- app(g, (M.Variable(0) : M.Term))
    let body <- app(f, argument)
    return (M.unary("lam", body) : M.Term)

#! The composition of `outer` after the two-place `inner`,
#! λy z. outer (inner y z).
export define compose_twice(outer : M.Term, inner : M.Term) : M.Term !{} =
    let shifted_outer <- M.weaken(outer)
    let shifted_inner <- M.weaken(inner)
    let f <- M.weaken(shifted_outer)
    let g <- M.weaken(shifted_inner)
    let first <- app(g, (M.Variable(1) : M.Term))
    let argument <- app(first, (M.Variable(0) : M.Term))
    let body <- app(f, argument)
    return (M.unary("lam", M.unary("lam", body)) : M.Term)
```

The raised subject applied to a predicate reduces to the predicate applied
to the subject, and a free variable in an operand is shifted past the new
binder.

```qvr example
let raised = raise(M.con("jo"))
expect M.normalize(M.binary("app", raised, M.con("sleeps"))) == M.binary("app", M.con("sleeps"), M.con("jo"))
expect raise(M.Variable(0)) == M.unary("lam", M.binary("app", M.Variable(0), M.Variable(1)))
expect compose_twice(M.con("not"), M.con("sees")) == M.unary("lam", M.unary("lam", M.binary("app", M.con("not"), M.binary("app", M.binary("app", M.con("sees"), M.Variable(1)), M.Variable(0)))))
```

## Combining dynamic meanings

In a dynamic semantics the meanings of constituents are functions from a
discourse state to a law over values and states, and a combinator is lifted
to act on them by
[`pds_terms.state.join`](https://github.com/quivers-dev/semantics/blob/main/packages/pds_terms/pds_terms/state.qvr.md#joining-two-meanings),
which threads the state from the left daughter to the right. `combine` does
this for one derivation step and also accumulates two counts, the forward
and the backward steps in the derivation so far. A meaning under construction
is thus a triple $(m, f, b)$, and a step by the combinator $\mathbf{c}$ gives

$$(m_1, f_1, b_1) \cdot (m_2, f_2, b_2) =
(\mathsf{join}(\mathbf{c}, m_1, m_2),\ f_1 + f_2 + \delta,\ b_1 + b_2 + 1 - \delta),$$

where $\delta$ is 1 for a forward step and 0 for a backward one. At the root,
$f + b$ is thus the number of binary steps in the derivation, provided that
lexical meanings start with counts of zero.

```qvr
#! Combine two meanings, each with its forward and backward step counts,
#! by `combinator`, counting the step as forward when `is_forward`.
export define combine(combinator : M.Term, left : M.Term * Int * Int, right : M.Term * Int * Int, is_forward : Bool) : M.Term * Int * Int !{} =
    let value <- State.join(combinator, left[0], right[0])
    return (value, left[1] + right[1] + int(is_forward), left[2] + right[2] + int(not is_forward))
```

The derivation of *Jo sleeps* by backward application, from two pure
lexical meanings, has one backward step, and its meaning returns
$\mathit{sleeps}\,\mathit{jo}$ and leaves the state alone.

```qvr
define jo_sleeps() : M.Term * Int * Int !{} =
    let jo <- State.pure(M.con("jo"))
    let sleeps <- State.pure(M.con("sleeps"))
    let combinator <- backward_apply()
    combine(combinator, (jo, 0, 0), (sleeps, 0, 0), false)
```

```qvr example
expect jo_sleeps() == (M.unary("lam", M.unary("ret", M.binary("pair", M.binary("app", M.con("sleeps"), M.con("jo")), M.Variable(0)))), 0, 1)
```

## References

- Steedman, M. (2000). *The Syntactic Process*. MIT Press. [doi:10.7551/mitpress/6591.001.0001](https://doi.org/10.7551/mitpress/6591.001.0001)
