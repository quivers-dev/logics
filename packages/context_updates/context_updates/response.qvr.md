---
title: "Responses to the question under discussion"
description: "Pops the question a participant answers, derives the law of its answer from the common ground, and scores or samples reports."
---

An experiment on meaning asks participants a question about a sentence:
how likely it is that something holds, how tall someone must be, whether a
conclusion follows. To fit a semantic theory to such data, the theory must
say what a participant's response is a response to. On the approach of
[Grove & White (2025)](https://doi.org/10.1007/s11050-025-09244-9), the
experimental prompt puts a question on the stack of questions under
discussion, and the response answers that question from the common ground
the stimulus left behind. A response model is then two parts: a semantic
part, which pops the question and reads its answer at each world the common
ground supports; and a measurement part, a law over observed reports given
an answer, which describes how participants use the response scale.

This module reads the semantic part from a [discourse
state](../context_updates.qvr.md) and takes the measurement part as a
parameter, any function from an answer to a law. For a finite common ground
and a degree question, `respond` turns the final state into a law over
degrees, and `response_log_density` and `sample_response` score and generate
reports under it. For a common ground given by a continuous law and a
question given by a function of the world, `world_report_log_density` and
`sample_world_report` do the same jointly with the world. The same semantics
can thus be fit with a [slider](response/slider.qvr.md), an [ordered beta
law](response/ordered_beta.qvr.md), or a binary judgment.

## Mixing in log space

A finite response law is a mixture over worlds, and its density is a sum
of products of world masses and report densities. In log space the sum is
a [log-sum-exp](https://en.wikipedia.org/wiki/LogSumExp). `log_add` computes
it for two terms,

$$\log(e^a + e^b) = \max(a, b) + \log\!\big(1 + e^{-|a - b|}\big),$$

and treats $-\infty$, the log of zero, as the identity.

```qvr
import context_updates as D
import context_updates.qud as Qud

#! The log of the sum of the masses whose logs are `first` and `second`.
export define log_add(first : Real, second : Real) : Real !{} =
    let zero = log_probability(0.0)
    if first == zero then
        return second
    else
        if second == zero then
            return first
        else
            return logsumexp([first, second])
```

```qvr
define quarter_plus_half() : Real !{} =
    let total <- log_add(log(0.25), log(0.5))
    return exp(total)

define zero_plus_half() : Real !{} =
    let total <- log_add(log_probability(0.0), log(0.5))
    return exp(total)
```

```qvr example [numbers=float64]
expect quarter_plus_half() == 0.75 within 1e-12
expect zero_plus_half() == 0.5 within 1e-12
```

## Degree questions

A degree question asks for the greatest degree $d$ such that something
holds to degree $d$, as in *how tall is Jo?* or *how likely is it that Jo
left?*. Over finitely many worlds, the question is determined by its
answer in each world, a vector $\delta$ of bounds, and it denotes the family
of propositions

$$d \mapsto \{w : \delta(w) \geq d\},$$

whose members shrink as $d$ grows. The answer is recovered from the family as
$\delta(w) = \max\{d : w \in \{w' : \delta(w') \geq d\}\}$. `holds` computes the
proposition for one degree.

```qvr
#! A degree question over `n` worlds, given by its answer in each world.
export family DegreeQuestion[n : Nat] : Type
    constructor AtMost : Real[Fin n] -> DegreeQuestion[n]

#! The worlds in which the answer to `question` is at least `degree`.
export define holds[n : Nat](question : DegreeQuestion[n], degree : Real) : Bool[Fin n] !{} =
    case question
        AtMost(bounds) =>
            return for world : Fin n. bounds[world] >= degree
```

```qvr
define at_least_half() : Bool[Fin 3] !{} =
    holds(AtMost([0.25, 0.5, 0.75]), 0.5)
```

```qvr example
expect at_least_half() == [false, true, true]
```

## The law of the answer

`respond` pops a degree question from a discourse state and pairs the
answer in each world with that world's normalized log mass. The result
represents the [pushforward](https://en.wikipedia.org/wiki/Pushforward_measure)
of the common ground $m$ along $\delta$,

$$P(d) = \sum_{w\,:\,\delta(w) = d} \frac{m(w)}{\sum_{w'} m(w')}.$$

When the common ground has no mass, as after contradictory assertions, the
result is `NoWorlds`, which assigns every report probability zero.

```qvr
#! A law over degrees: the answer in each world and its log probability,
#! or no worlds.
export family DegreeLaw[n : Nat] : Type
    constructor NoWorlds : DegreeLaw[n]
    constructor WeightedDegrees : Real[Fin n] * Real[Fin n] -> DegreeLaw[n]

#! The law of the answer to the degree question on top of `state`.
export define respond[n : Nat, Rest : Type, Context : Type](state : D.State[Real[Fin n], Qud.Frame[DegreeQuestion[n], Rest], Context]) : DegreeLaw[n] !{} =
    let popped <- D.pop_question(state)
    case (popped[0], popped[1])
        (AtMost(bounds), D.Discourse(worlds, _, _)) =>
            let total = logsumexp(worlds)
            if total == log_probability(0.0) then
                return NoWorlds
            else
                let probabilities = for w : Fin n. worlds[w] - total
                return WeightedDegrees(bounds, probabilities)
```

## Scoring and generating reports

Given a law over degrees and a report law for each degree, the density of
an observed report $y$ marginalizes the worlds:

$$p(y) = \sum_{w} P(w)\, p(y \mid \delta(w)).$$

`response_log_density` computes its log. It skips a world of zero mass without
building its report law, since an excluded world's degree may be an invalid
parameter for that law, such as a negative scale.
`sample_response` generates a report by drawing a world from the common
ground and then a report from that world's law, at two named sites, so that
an inference algorithm can condition on either. The draws are performed
through the instance `answer_draws`, which a caller handles: forwarding
them to a program's `random` instance samples or scores them, and a
handler that replays recorded values scores a given response.

```qvr
#! The draws made by response generation.
export instance answer_draws : Random

#! The log density of `observed` under `degrees` and the report law
#! `report`, marginalizing worlds.
export define response_log_density[n : Nat, Result : Type](
    degrees : DegreeLaw[n],
    report : Real -> Sampleable[Result] !{},
    observed : Result,
) : LogWeight !{} =
    case degrees
        NoWorlds =>
            return weight(log_probability(0.0))
        WeightedDegrees(bounds, weights) =>
            let count = int(sum over world : Fin n. 1.0)
            let density <- components[n, Result](bounds, weights, report, observed, count, log_probability(0.0))
            return weight(density)

define components[n : Nat, Result : Type](
    bounds : Real[Fin n],
    weights : Real[Fin n],
    report : Real -> Sampleable[Result] !{},
    observed : Result,
    remaining : Int,
    accumulated : Real,
) : Real !{} =
    if remaining == 0 then
        return accumulated
    else
        let index = remaining - 1
        let mass = weights[index]
        if mass == log_probability(0.0) then
            components[n, Result](bounds, weights, report, observed, index, accumulated)
        else
            let kernel <- report(bounds[index])
            let density = mass + weight_value(log_prob(kernel, observed))
            let combined <- log_add(accumulated, density)
            components[n, Result](bounds, weights, report, observed, index, combined)

#! A generated report, or none when the common ground has no mass.
export family Response[Result : Type] : Type
    constructor Unsupported : Response[Result]
    constructor Reported : Result -> Response[Result]

#! Draw a world at `world_site` and its report at `report_site`.
export define sample_response[n : Nat, Result : Type](
    degrees : DegreeLaw[n],
    report : Real -> Sampleable[Result] !{},
    world_site : Site[Int],
    report_site : Site[Result],
) : Response[Result] !{answer_draws} =
    case degrees
        NoWorlds =>
            return Unsupported
        WeightedDegrees(bounds, weights) =>
            let world <- perform answer_draws.sample(world_site, Categorical(logits=weights))
            let kernel <- report(bounds[world])
            let observation <- perform answer_draws.sample(report_site, kernel)
            return Reported(observation)
```

## Questions over a continuous common ground

When the common ground is a law over a continuous world, such as a height,
the question on the stack is a function from worlds to answers, and the
world is usually observed or inferred along with the report rather than
summed out. `world_report_log_density` scores a world and a report jointly,
$\log p(w) + \log p(y \mid q(w))$, and `sample_world_report` draws both. A
world outside the support of the common ground has log density $-\infty$,
and its report law is not evaluated.

```qvr
#! The report law for the answer to `question` at `world`.
export define report_in_world[World : Type, Answer : Type, Result : Type](
    question : World -> Answer !{},
    report : Answer -> Sampleable[Result] !{},
    world : World,
) : Sampleable[Result] !{} =
    let answer <- question(world)
    report(answer)

#! The joint log density of `world` and `observed` under the common ground
#! and the question on top of `state`.
export define world_report_log_density[World : Type, Answer : Type, Result : Type, Rest : Type, Context : Type](
    state : D.State[Sampleable[World], Qud.Frame[World -> Answer !{}, Rest], Context],
    report : Answer -> Sampleable[Result] !{},
    world : World,
    observed : Result,
) : LogWeight !{} =
    let popped <- D.pop_question(state)
    case popped[1]
        D.Discourse(posterior, _, _) =>
            let mass = weight_value(log_prob(posterior, world))
            if mass == log_probability(0.0) then
                return weight(mass)
            else
                let law <- report_in_world(popped[0], report, world)
                return weight(mass + weight_value(log_prob(law, observed)))

#! Draw a world from the common ground of `state` and then its report.
export define sample_world_report[World : Type, Answer : Type, Result : Type, Rest : Type, Context : Type](
    state : D.State[Sampleable[World], Qud.Frame[World -> Answer !{}, Rest], Context],
    report : Answer -> Sampleable[Result] !{},
    world_site : Site[World],
    report_site : Site[Result],
) : Result !{answer_draws} =
    let popped <- D.pop_question(state)
    case popped[1]
        D.Discourse(posterior, _, _) =>
            let world <- perform answer_draws.sample(world_site, posterior)
            let law <- report_in_world(popped[0], report, world)
            perform answer_draws.sample(report_site, law)
```

## A worked example

Three worlds have prior masses $0.2$, $0.3$, $0.5$. A polar question is
asked, an assertion excludes the middle world, and a degree question with
answers $0.2$, $-1$, and $1$ is asked. The excluded world's answer, $-1$,
would be an invalid scale for a normal report law with scale equal to the
degree, and since its world has no mass the law is never built. The density
of a report $y = 0.4$ is

$$p(0.4) = \tfrac{2}{7}\,\mathcal{N}(0.4; 0.2, 0.2) + \tfrac{5}{7}\,\mathcal{N}(0.4; 1, 1).$$

```qvr
family PolarStack : Type = Qud.Frame[Bool[Fin 3], Qud.Empty]
family DegreeStack : Type = Qud.Frame[DegreeQuestion[3], PolarStack]

define excluding_middle(state : D.State[Real[Fin 3], PolarStack, Int]) : Bool[Fin 3] * D.State[Real[Fin 3], PolarStack, Int] !{} =
    return ([true, false, true], state)

define finite_restrict(worlds : Real[Fin 3], evidence : Bool[Fin 3]) : Real[Fin 3] !{} =
    return select(evidence, worlds, log_probability(0.0))

define degree_discourse(worlds : Real[Fin 3], bounds : Real[Fin 3]) : D.State[Real[Fin 3], DegreeStack, Int] !{} =
    let base <- D.initial(worlds, 0)
    let polar <- D.push_question(base, [false, true, true])
    let asserted <- D.assert(polar, excluding_middle, finite_restrict)
    D.push_question(asserted, AtMost(bounds))

define normal_report(degree : Real) : Sampleable[Real] !{} =
    return Normal(loc=degree, scale=degree)

define report_density(observed : Real) : Real !{} =
    let state <- degree_discourse([log(0.2), log(0.3), log(0.5)], [0.2, -1.0, 1.0])
    let law <- respond(state)
    let density <- response_log_density(law, normal_report, observed)
    return exp(weight_value(density))

define normal_pdf(value : Real, centre : Real, scale : Real) : Real !{} =
    let z = (value - centre) / scale
    return exp(-0.5 * z * z) / (scale * sqrt(2.0 * 3.141592653589793))

define expected_density(observed : Real) : Real !{} =
    let left <- normal_pdf(observed, 0.2, 0.2)
    let right <- normal_pdf(observed, 1.0, 1.0)
    return (2.0 * left + 5.0 * right) / 7.0

define contradictory_density(observed : Real) : Real !{} =
    let state <- degree_discourse([log_probability(0.0), 0.0, log_probability(0.0)], [0.2, -1.0, 1.0])
    let law <- respond(state)
    let density <- response_log_density(law, normal_report, observed)
    return exp(weight_value(density))
```

```qvr example [numbers=float64]
expect report_density(0.4) == expected_density(0.4) within 1e-12
expect contradictory_density(0.4) == 0.0 within 0.0
```

The same law scores a binary judgment when the report law is a Bernoulli
law whose probability is the degree. The probability of a *yes* is then
$\tfrac{2}{7} \cdot 0.2 + \tfrac{5}{7} \cdot 1$.

```qvr
define binary_report(degree : Real) : Sampleable[Bool] !{} =
    return Bernoulli(probs=degree)

define yes_probability() : Real !{} =
    let state <- degree_discourse([log(0.2), log(0.3), log(0.5)], [0.2, -1.0, 1.0])
    let law <- respond(state)
    let density <- response_log_density(law, binary_report, true)
    return exp(weight_value(density))
```

```qvr example [numbers=float64]
expect yes_probability() == 0.7714285714285715 within 1e-12
```

## References

- Grove, J., & White, A. S. (2025). Factivity, presupposition projection, and the role of discrete knowledge in gradient inference judgments. *Natural Language Semantics*, 34(1), 1–45. [doi:10.1007/s11050-025-09244-9](https://doi.org/10.1007/s11050-025-09244-9)
