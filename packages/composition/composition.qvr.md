# Combinators of categorial composition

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
of [`meaning`](https://github.com/quivers-dev/semantics/tree/main/packages/meaning),
together with term-level raising and composition, and `combine`, which
applies a combinator to two state-passing meanings through
`meaning.state.join` and counts the forward and backward steps of the
derivation. The counts are what a [rule
weighting](composition/weights.qvr.md) scores. [`composition.types`](composition/types.qvr.md)
gives the semantic type of a category.

## The combinators

With de Bruijn indices, $\lambda f.\,\lambda x.\,f\,x$ is
$\lambda.\lambda.\,1\,0$. Each combinator takes the meaning of the left
daughter first and the right daughter second, so the backward combinators
take the argument first.

| Combinator | Rule | Term |
| --- | --- | --- |
| `forward_apply` | $X/Y \quad Y \Rightarrow X$ | $\lambda f\,x.\ f\,x$ |
| `backward_apply` | $Y \quad X\backslash Y \Rightarrow X$ | $\lambda x\,f.\ f\,x$ |
| `forward_compose` | $X/Y \quad Y/Z \Rightarrow X/Z$ | $\lambda f\,g\,z.\ f\,(g\,z)$ |
| `backward_compose` | $Y\backslash Z \quad X\backslash Y \Rightarrow X\backslash Z$ | $\lambda g\,f\,z.\ f\,(g\,z)$ |

```qvr
import meaning as M
import meaning.state as State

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

Applying a combinator to two constants and normalizing gives the expected
term. Composition of *not* and *sleeps* is the property
$\lambda z.\ \mathit{not}\,(\mathit{sleeps}\,z)$:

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
used by generalized composition ($B^2$). Each weakens its operands by the
binders it introduces, so free variables of the operands keep their
referents.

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
to act on them by `meaning.state.join`, which threads the state from the
left daughter to the right. `combine` does this for one derivation step and
also accumulates two counts, the forward and the backward steps in the
derivation so far. A meaning under construction is thus a triple of a term
and its two counts.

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
let derived = jo_sleeps()
expect derived[0] == M.unary("lam", M.unary("ret", M.binary("pair", M.binary("app", M.con("sleeps"), M.con("jo")), M.Variable(0))))
expect derived[1] == 0
expect derived[2] == 1
```

## References

- Steedman, M. (2000). *The Syntactic Process*. MIT Press. [doi:10.7551/mitpress/6591.001.0001](https://doi.org/10.7551/mitpress/6591.001.0001)
