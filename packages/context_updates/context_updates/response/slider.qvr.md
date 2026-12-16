# Slider responses

Many judgment experiments collect responses on a slider, which a
participant moves to a point between two labeled ends and which records
one of finitely many integer positions. A semantic theory predicts a
continuous quantity, a probability or a degree, so fitting the theory
needs a law over recorded positions given that quantity. This module
gives such a law for a slider with `levels` positions $1, \ldots, L$, read
as the points $0, 1/(L-1), \ldots, 1$ of the unit interval.

A recorded position $r$ stands for the bin of latent values nearest to its
point, the interval $[(r - 1.5)/(L-1), (r - 0.5)/(L-1)]$. The latent value
is normal around the predicted location, and the probability of $r$ is the
mass of its bin. The two ends of the scale need a decision about the
latent mass outside $[0, 1]$, and the module offers two:

- **Censoring.** The ends absorb the tails: position $1$ receives all mass
  below its upper edge, and position $L$ all mass above its lower edge. This
  models a slider that stops at its ends, so that a participant who would
  have gone further records an end.
- **Truncation.** The latent law is restricted to $[0, 1]$ and
  renormalized, and each bin is clipped to the interval. This models
  participants who never intend a value outside the scale.

```qvr
import context_updates.response as R

#! How the ends of the scale treat latent mass outside [0, 1].
export family Bounds : Type
    constructor Censor : Bounds
    constructor Truncate : Bounds

#! The log probability of recording position `rating` of `levels` when the
#! latent value is normal with `mean` and `scale`.
export define bin_mass(rating : Int, levels : Int, mean : Real, scale : Real, bounds : Bounds) : Real !{} =
    let base = Normal(loc=mean, scale=scale)
    let width = real(levels - 1)
    let lo = (real(rating) - 1.5) / width
    let hi = (real(rating) - 0.5) / width
    case bounds
        Censor =>
            if rating == 1 then
                return weight_value(log_mass(Restrict(base=base, high=hi)))
            else
                if rating == levels then
                    return weight_value(log_mass(Restrict(base=base, low=lo)))
                else
                    return weight_value(log_mass(Restrict(base=base, low=lo, high=hi)))
        Truncate =>
            let lower = max(0.0, lo)
            let upper = min(1.0, hi)
            let support = weight_value(log_mass(Restrict(base=base, low=0.0, high=1.0)))
            return weight_value(log_mass(Restrict(base=base, low=lower, high=upper))) - support
```

Under censoring the masses of all positions sum to one, because the bins
and the two tails partition the real line. Under truncation they also sum
to one, because the clipped bins partition $[0, 1]$. The examples check
both on a five-position slider.

```qvr
define total(levels : Int, mean : Real, scale : Real, bounds : Bounds, rating : Int, accumulated : Real) : Real !{} =
    if rating > levels then
        return accumulated
    else
        let mass <- bin_mass(rating, levels, mean, scale, bounds)
        total(levels, mean, scale, bounds, rating + 1, accumulated + exp(mass))
```

```qvr example [numbers=float64]
expect total(5, 0.3, 0.2, Censor(), 1, 0.0) == 1.0 within 1e-12
expect total(5, 0.3, 0.2, Truncate(), 1, 0.0) == 1.0 within 1e-12
expect total(100, 0.9, 0.05, Censor(), 1, 0.0) == 1.0 within 1e-12
```

## Polar answers on a slider

When the question is polar, the semantic law is a pair of log masses for
*no* and *yes*. Two links map it to a slider location, given the locations
`low` and `high` that a participant uses for a certain *no* and a certain
*yes*:

- **Answer mixture.** The participant answers the question, *no* or *yes*,
  with the semantic probabilities, and reports around the location for that
  answer. The law of a rating is a two-component mixture.
- **Probability centred.** The participant reports the probability of
  *yes*, placed between the two locations, as
  $\mathit{low} + P(\mathit{yes})(\mathit{high} - \mathit{low})$.

The two links make different predictions about the shape of the response
distribution, bimodal or unimodal, and so can be compared on data. A
rating outside the scale, a non-positive scale, or `low` above `high` has
probability zero.

```qvr
#! How a polar answer law places the slider.
export family Link : Type
    constructor AnswerMixture : Link
    constructor ProbabilityCentred : Link

#! The log probability of `rating` given the log masses `no` and `yes` of
#! a polar answer.
export define polar_rating_log_probability(
    no : Real, yes : Real, rating : Int, levels : Int,
    low : Real, high : Real, scale : Real, link : Link, bounds : Bounds,
) : Real !{} =
    if rating < 1 || rating > levels || scale <= 0.0 || low > high then
        return log_probability(0.0)
    else
        case link
            AnswerMixture =>
                let negative <- bin_mass(rating, levels, low, scale, bounds)
                let positive <- bin_mass(rating, levels, high, scale, bounds)
                R.log_add(no + negative, yes + positive)
            ProbabilityCentred =>
                let location = low + exp(yes) * (high - low)
                bin_mass(rating, levels, location, scale, bounds)
```

With a probability of *yes* of $3/4$, the mixture link puts most of its
mass near the *yes* end, and the centred link puts it at $0.75$ on a scale
from $0$ to $1$. The examples compare the probability of the top position
and of the position nearest $0.75$ under the two links.

```qvr
define top_and_middle(link : Link) : Real * Real !{} =
    let no = log(0.25)
    let yes = log(0.75)
    let top <- polar_rating_log_probability(no, yes, 5, 5, 0.0, 1.0, 0.1, link, Censor())
    let middle <- polar_rating_log_probability(no, yes, 4, 5, 0.0, 1.0, 0.1, link, Censor())
    return (exp(top), exp(middle))

define mixture_prefers_top() : Bool !{} =
    let masses <- top_and_middle(AnswerMixture())
    return masses[0] > masses[1]

define centred_prefers_middle() : Bool !{} =
    let masses <- top_and_middle(ProbabilityCentred())
    return masses[1] > masses[0]

define off_scale_rating() : Real !{} =
    let mass <- polar_rating_log_probability(log(0.5), log(0.5), 6, 5, 0.0, 1.0, 0.1, AnswerMixture(), Censor())
    return exp(mass)
```

```qvr example [numbers=float64]
expect mixture_prefers_top()
expect centred_prefers_middle()
expect off_scale_rating() == 0.0 within 0.0
```
