---
title: "Ordered beta responses"
description: "Kubinec's ordered beta law for bounded responses with point masses at both ends, computed stably and binned to recorded slider positions."
---

Responses on a bounded scale often pile up at its ends, where participants
move a slider all the way to *certainly not* or *certainly*. A beta law
cannot represent this, since it gives each end probability zero, and a
censored normal law, as in the [slider module](slider.qvr.md), ties the
mass at the ends to the spread of the latent value. The
[ordered beta law](https://doi.org/10.1017/pan.2022.20) of Kubinec (2023)
separates the two. A linear predictor $\eta$ and two cutpoints
$k_1 < k_2$ split the scale into three outcomes, as in an [ordered
logit](https://en.wikipedia.org/wiki/Ordered_logit) model:

$$P(0) = 1 - \sigma(\eta - k_1), \qquad
P(\text{interior}) = \sigma(\eta - k_1) - \sigma(\eta - k_2), \qquad
P(1) = \sigma(\eta - k_2),$$

where $\sigma$ is the logistic function. An interior response is then
distributed as $\mathrm{Beta}(\mu\phi, (1-\mu)\phi)$ with mean
$\mu = \sigma(\eta)$ and concentration $\phi$, so that a single predictor moves
both the point masses and the interior mean. A semantic theory determines
$\eta$, for instance as the log odds of the answer *yes*, and the
cutpoints and concentration describe how participants use the scale.

## The three components

The interior probability is a difference of two logistic values that are
close together when $k_1$ and $k_2$ are, and the subtraction loses
precision there. Since $\sigma(a) - \sigma(b) = (1 - e^{b-a})\,\sigma(a)\,\sigma(-b)$
for $a = \eta - k_1$ and $b = \eta - k_2$, `ordered_beta_components`
computes it as a product instead, with $1 - e^{x}$ computed by `expm1`.

```qvr
#! The probabilities of the lower end, the interior, and the upper end for
#! the linear predictor `eta` and cutpoints `lower_cut` < `upper_cut`.
export define ordered_beta_components(eta : Real, lower_cut : Real, upper_cut : Real) : Real * Real * Real !{} =
    let low = sigmoid(lower_cut - eta)
    let high = sigmoid(eta - upper_cut)
    let middle = -expm1(lower_cut - upper_cut) * sigmoid(eta - lower_cut) * sigmoid(upper_cut - eta)
    return (low, middle, high)
```

```qvr
define symmetric_components() : Real * Real * Real !{} =
    ordered_beta_components(0.0, -log(3.0), log(3.0))
```

```qvr example [numbers=float64]
expect symmetric_components() == (0.25, 0.5, 0.25) within 1e-15
```

## Recorded positions

A slider with `levels` positions $1, \ldots, L$ records position $r$ for
the point $(r-1)/(L-1)$. To give recorded positions probabilities, each
interior position receives the beta mass of its bin of width $1/(L-1)$,
and each end receives its point mass together with the beta mass of its
half-bin. In log space, with $\Delta_1 = \eta - k_1$ and $\Delta_2 = k_2 - \eta$,

$$\log P(r) = \operatorname{logsumexp}\big(
[r = 1] - \log(1 + e^{\Delta_1}),\;
\log(1 - e^{k_1 - k_2}) - \log(1 + e^{-\Delta_1}) - \log(1 + e^{-\Delta_2}) + \log B(r),\;
[r = L] - \log(1 + e^{\Delta_2})\big),$$

where $B(r)$ is the beta mass of the bin of $r$, $[\cdot]$ is $0$ when its
condition holds and $-\infty$ otherwise, and every logistic term is a
[softplus](https://en.wikipedia.org/wiki/Softplus), which keeps the
computation stable for large $|\eta|$. A position outside $1, \ldots, L$ has
probability zero.

```qvr
#! The log probability of recording position `rating` of `levels` under
#! the ordered beta law with linear predictor `eta`, cutpoints
#! `lower_cut` < `upper_cut`, and positive `concentration`.
export define ordered_beta_log_mass(
    eta : Real, lower_cut : Real, upper_cut : Real, concentration : Real, rating : Int, levels : Int,
) : Real !{} =
    let width = real(levels - 1)
    let position = max(0.0, min(width, real(rating) - 1.0))
    let lower = max(0.0, (position - 0.5) / width)
    let upper = min(1.0, (position + 0.5) / width)
    let alpha = concentration * sigmoid(eta)
    let beta = concentration * sigmoid(-eta)
    let beta_log_mass = weight_value(log_mass(Restrict(base=Beta(concentration1=alpha, concentration0=beta), low=lower, high=upper)))
    let log_gap = log(-expm1(lower_cut - upper_cut))
    let low_difference = eta - lower_cut
    let high_difference = upper_cut - eta
    let valid = log_probability(real(rating >= 1 && rating <= levels))
    let atom_lower = log_probability(real(rating == 1))
    let atom_upper = log_probability(real(rating == levels))
    let lower_term = atom_lower - softplus(low_difference)
    let upper_term = atom_upper - softplus(high_difference)
    let middle_term = log_gap - softplus(-low_difference) - softplus(-high_difference) + beta_log_mass
    return logsumexp([lower_term, middle_term, upper_term]) + valid
```

The probabilities of all positions sum to one, since the interior bins and
the two half-bins partition $[0, 1]$ and the three components sum to one.
The end positions receive at least their point masses.

```qvr
define total(levels : Int, rating : Int, accumulated : Real) : Real !{} =
    if rating > levels then
        return accumulated
    else
        let mass <- ordered_beta_log_mass(log(2.0), 0.0, log(6.0), 3.0, rating, levels)
        total(levels, rating + 1, accumulated + exp(mass))

define ends_cover_atoms() : Bool !{} =
    let parts <- ordered_beta_components(0.0, -log(3.0), log(3.0))
    let low <- ordered_beta_log_mass(0.0, -log(3.0), log(3.0), 2.0, 1, 100)
    let high <- ordered_beta_log_mass(0.0, -log(3.0), log(3.0), 2.0, 100, 100)
    return exp(low) >= parts[0] && exp(high) >= parts[2]

define off_scale_mass() : Real !{} =
    let mass <- ordered_beta_log_mass(0.0, -1.0, 1.0, 3.0, 101, 100)
    return exp(mass)
```

```qvr example [numbers=float64]
expect total(100, 1, 0.0) == 1.0 within 1e-10
expect total(7, 1, 0.0) == 1.0 within 1e-10
expect ends_cover_atoms()
expect off_scale_mass() == 0.0 within 0.0
```

## References

- Kubinec, R. (2023). Ordered beta regression: A parsimonious, well-fitting model for continuous data with lower and upper bounds. *Political Analysis*, 31(4), 519–536. [doi:10.1017/pan.2022.20](https://doi.org/10.1017/pan.2022.20)
