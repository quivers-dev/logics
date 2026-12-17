---
title: "A probabilistic common ground"
description: "Represents a finite common ground as unnormalized world log masses, conditioned by assertion and readable as an effect inside meanings."
---

The [common ground](https://plato.stanford.edu/entries/common-ground-pragmatics/)
of a conversation is the information its participants take to be shared,
and an assertion, once accepted, adds its content to it
([Stalnaker, 1978](https://doi.org/10.1163/9789004368873_013)). When the
common ground is a set of worlds, adding a proposition intersects the set
with it. In a probabilistic semantics the common ground is a measure over
worlds, and accepting a proposition conditions the measure on it
([Grove & White, 2025](https://doi.org/10.1007/s11050-025-09244-9)).

This module represents a finite common ground as a vector of world log
masses that need not be normalized. Conditioning on a proposition sets the
mass of every excluded world to zero ($-\infty$ in log space) and leaves the
others as they are. Normalization is deferred to the point where a
probability is read. The conversation's operations are also available as an
effect, `Ground`, through which a meaning can read and update the common
ground without receiving it as an argument.

## Conditioning

`restrict_weights` conditions log masses on a proposition, given as a
Boolean vector over worlds. For a mass function $m$ and a proposition $A$, it
returns

$$(m|_A)(w) = \begin{cases} m(w) & w \in A\\ 0 & w \notin A.\end{cases}$$

Since $(m|_A)|_B = m|_{A \cap B}$, a sequence of assertions has the same effect
in any order, and asserting a proposition twice has the effect of asserting
it once, as on the set-based view of the common ground. Where $m$ gives
positive mass to every world, the worlds with positive mass after the
assertions are exactly those in the intersection of the asserted
propositions.

`conditional_mass` reads the probability of an event $E$ given evidence $A$,

$$\log P(E \mid A) = \log \sum_{w \in A \cap E} m(w) - \log \sum_{w \in A} m(w).$$

It returns the log of the evidence's total mass together with this value, or
`Impossible` when the evidence has no mass, so that a caller can tell a
contradictory context apart from an improbable event.

```qvr
#! Condition the world log masses `weights` on `evidence`.
export define restrict_weights[n : Nat](weights : Real[Fin n], evidence : Bool[Fin n]) : Real[Fin n] !{} =
    return select(evidence, weights, log_probability(0.0))

#! The log mass of the evidence and the log conditional probability of the
#! event, or `Impossible` when the evidence has no mass.
export family ConditionalMass : Type
    constructor Impossible : ConditionalMass
    constructor Conditional : Real * Real -> ConditionalMass

#! The conditional probability of `event` given `evidence` under
#! `log_weights`.
export define conditional_mass[n : Nat](
    log_weights : Real[Fin n],
    evidence : Bool[Fin n],
    event : Bool[Fin n],
) : ConditionalMass !{} =
    let zero = log_probability(0.0)
    let supported <- restrict_weights(log_weights, evidence)
    let denominator = logsumexp(supported)
    if denominator == zero then
        return (Impossible() : ConditionalMass)
    else
        let numerator = logsumexp(select(event, supported, zero))
        if numerator == zero then
            return (Conditional(denominator, zero) : ConditionalMass)
        else
            return (Conditional(denominator, numerator - denominator) : ConditionalMass)
```

With world masses $0.2$, $0.3$, $0.5$, the evidence $\{w_0, w_2\}$ has mass
$0.7$, and the event $\{w_2\}$ has conditional probability $5/7$:

```qvr
define three_worlds() : Real[Fin 3] !{} =
    return [log(0.2), log(0.3), log(0.5)]

define given_first_and_last() : Real * Real !{} =
    let weights <- three_worlds()
    let mass <- conditional_mass(weights, [true, false, true], [false, false, true])
    case mass
        Conditional(evidence, event) =>
            return (exp(evidence), exp(event))
        Impossible =>
            return (0.0, 0.0)

define restricted_masses() : Real[Fin 3] !{} =
    let weights <- three_worlds()
    let restricted <- restrict_weights(weights, [true, false, true])
    return for w : Fin 3. exp(restricted[w])

define contradiction_is_impossible() : Bool !{} =
    let weights <- three_worlds()
    let mass <- conditional_mass(weights, [false, false, false], [true, true, true])
    case mass
        Impossible =>
            return true
        Conditional(_, _) =>
            return false
```

```qvr example [numbers=float64]
expect restricted_masses() == [0.2, 0.0, 0.5] within 1e-12
expect given_first_and_last() == (0.7, 0.7142857142857143) within 1e-12
expect contradiction_is_impossible()
```

## The common ground as an effect

A meaning that consults the context performs `read`, which returns the
current world masses together with two further components whose types the
caller chooses: the question under discussion and whatever lexical
parameters the theory keeps in the context. A meaning that asserts performs
`assert_mask` with the proposition it adds.

```qvr
#! The operations on a common ground over `n` worlds, with a question of
#! type `Question` and lexical parameters of type `Lexical`.
export effect Ground[n : Nat, Question : Type, Lexical : Type]
    read : Unit -> Real[Fin n] * Question * Lexical
    assert_mask : Bool[Fin n] -> Unit
```

`update` interprets the effect by state passing: it holds the current
masses, answers `read` with them, and conditions them on each assertion.
`audit` does the same and also counts the assertions, returning the count
with the result, so that a test can check how many updates an interpretation
performed.

```qvr
#! Interpret `Ground` by conditioning the held masses on each assertion.
export handler update[n : Nat, Question : Type, Lexical : Type, Result : Type] for Ground[n, Question, Lexical] : Result -> Result with (weights : Real[Fin n], qud : Question, lexical : Lexical) [coverage=total, forwards=none, implementation=authored]
    return result =>
        return result
    read resumes 1 =>
        resume((weights, qud, lexical))
    assert_mask(evidence : Bool[Fin n]) resumes 1 =>
        let next <- restrict_weights(weights, evidence)
        resume() with (next, qud, lexical)

#! Interpret `Ground` as `update` does, and count the assertions.
export handler audit[n : Nat, Question : Type, Lexical : Type, Result : Type] for Ground[n, Question, Lexical] : Result -> Result * Int with (weights : Real[Fin n], qud : Question, lexical : Lexical, assertions : Int) [coverage=total, forwards=none, implementation=authored]
    return result =>
        return (result, assertions)
    read resumes 1 =>
        resume((weights, qud, lexical))
    assert_mask(evidence : Bool[Fin n]) resumes 1 =>
        let next <- restrict_weights(weights, evidence)
        resume() with (next, qud, lexical, assertions + 1)
```

The interpretation below asserts that the actual world is not $w_1$, then
asserts that it is not $w_0$, and reads the probability of $w_2$ from the
updated common ground. Under `update` the answer is one; under `audit` it is
one, with two assertions counted.

```qvr
instance conversation : Ground[3, Bool, Int]

define two_assertions() : Real !{conversation} =
    perform conversation.assert_mask([true, false, true])
    perform conversation.assert_mask([false, true, true])
    let context <- perform conversation.read()
    let masses = context[0]
    return exp(masses[2] - logsumexp(masses))

define updated() : Real !{} =
    let weights <- three_worlds()
    handle conversation with update(weights, false, 0) in
        two_assertions()

define audited_probability() : Real !{} =
    let result <- audited()
    return result[0]

define audited_count() : Int !{} =
    let result <- audited()
    return result[1]

define audited() : Real * Int !{} =
    let weights <- three_worlds()
    handle conversation with audit(weights, false, 0, 0) in
        two_assertions()
```

```qvr example [numbers=float64]
expect updated() == 1.0 within 1e-12
expect audited_probability() == 1.0 within 1e-12
expect audited_count() == 2
```

## References

- Grove, J., & White, A. S. (2025). Factivity, presupposition projection, and the role of discrete knowledge in gradient inference judgments. *Natural Language Semantics*, 34(1), 1–45. [doi:10.1007/s11050-025-09244-9](https://doi.org/10.1007/s11050-025-09244-9)
- Stalnaker, R. C. (1978). Assertion. In P. Cole (Ed.), *Syntax and Semantics 9: Pragmatics* (pp. 315–332). Academic Press. [doi:10.1163/9789004368873_013](https://doi.org/10.1163/9789004368873_013)
