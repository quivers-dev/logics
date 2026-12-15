# Weighting derivations by their rules

A sentence with several derivations may have several readings, and a
probabilistic grammar assigns each derivation a weight. The simplest
weighting that distinguishes derivations by their rules gives each rule
type a log weight and scores a derivation by the sum of the log weights of
its rule applications, a [log-linear
model](https://en.wikipedia.org/wiki/Log-linear_model) whose features are
rule counts. For a categorial grammar whose combinators are counted by
direction, as `composition.combine` does, a derivation with $f$ forward and
$b$ backward steps has log weight

$$f\,w_{\to} + b\,w_{\leftarrow}.$$

Fitting the two weights to data then measures a preference for one
direction of combination, for instance for derivations that consume
arguments in surface order.

A rule type that a derivation never uses contributes nothing, even when
its weight is $-\infty$, which a model uses to exclude a rule type
entirely. `occurrences` therefore returns zero for a zero count rather than
computing $0 \cdot (-\infty)$, which is undefined.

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

```qvr example [numbers=float64]
expect rule_log_weight(2, 1, [log(0.5), log(0.25)]) == 2.0 * log(0.5) + log(0.25) within 1e-12
expect rule_log_weight(3, 0, [log(0.5), log_probability(0.0)]) == 3.0 * log(0.5) within 1e-12
expect rule_log_weight(0, 1, [log_probability(0.0), log(0.5)]) == log(0.5) within 1e-12
```
