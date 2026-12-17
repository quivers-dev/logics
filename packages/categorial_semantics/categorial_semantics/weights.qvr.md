---
title: "Weighting derivations by their rules"
description: "Scores a categorial derivation by the log weights of its forward and backward steps, for log-linear models over derivations."
---

A sentence with several derivations may have several readings, and a
probabilistic grammar assigns each derivation a weight. One simple weighting
gives each rule type a log weight and scores a derivation by the sum of the
log weights of its rule applications. This is a [log-linear
model](https://en.wikipedia.org/wiki/Log-linear_model) whose features are
rule counts. When steps are counted by direction, as
[`combine`](../categorial_semantics.qvr.md#combining-dynamic-meanings) counts
them, a derivation $d$ with $f(d)$ forward and $b(d)$ backward steps has the
log weight

$$\log w(d) = f(d)\,w_{\to} + b(d)\,w_{\leftarrow},$$

and the probability of $d$ among the derivations $D(s)$ of a sentence $s$ is

$$p(d \mid s) = \frac{w(d)}{\sum_{d' \in D(s)} w(d')}.$$

`rule_log_weight` computes the first quantity and leaves the normalization to
the chart or model that enumerates $D(s)$. The weights matter only through
differences among the derivations of one sentence. If every derivation of $s$
has the same number $n$ of steps, for instance, then $b(d) = n - f(d)$, and
$p(d \mid s)$ depends only on $w_{\to} - w_{\leftarrow}$. Data from such
sentences can thus identify a preference for one direction over the other but
not the two weights separately.

A model can exclude a rule type by giving it the weight $-\infty$. A
derivation that never uses that type should be unaffected, though the product
$0 \cdot (-\infty)$ is undefined in floating-point arithmetic. `occurrences`
thus returns zero for a zero count without multiplying.

```qvr
define occurrences(count : Int, log_weight : Real) : Real !{} =
    if count == 0 then
        return 0.0
    else
        return real(count) * log_weight

#! The log weight of a derivation with `forward` forward and `backward`
#! backward steps, under the weights of the two directions.
export define rule_log_weight(forward : Int, backward : Int, weights : Real[Fin 2]) : Real !{} =
    let forward_weight <- occurrences(forward, weights[0])
    let backward_weight <- occurrences(backward, weights[1])
    return forward_weight + backward_weight
```

With weights $1/2$ and $1/4$, two forward steps and one backward step
have weight $(1/2)^2 \cdot 1/4 = 1/16$; a direction of weight zero
excludes only the derivations that use it.

```qvr
define derivation_weight(forward : Int, backward : Int, forward_weight : Real, backward_weight : Real) : Real !{} =
    let total <- rule_log_weight(forward, backward, [log(forward_weight), log(backward_weight)])
    return exp(total)
```

```qvr example [numbers=float64]
expect derivation_weight(2, 1, 0.5, 0.25) == 0.0625 within 1e-12
expect derivation_weight(3, 0, 0.5, 0.0) == 0.125 within 1e-12
expect derivation_weight(0, 1, 0.0, 0.5) == 0.5 within 1e-12
```
