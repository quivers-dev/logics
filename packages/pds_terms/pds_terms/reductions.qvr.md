---
title: "Reductions of arithmetic, logic, probability, and records"
description: "Delta rules for the constants of Probabilistic Dynamic Semantics as one handler, which another vocabulary's handler can reuse for shared constants."
---

The [term language](../pds_terms.qvr.md) normalizes the structure of a
meaning: it contracts abstractions and projections, and it applies the unit
and associativity laws of the monad. A probabilistic semantics also needs
its constants to compute.
The probability that $p$ holds when $p$ is drawn from a Bernoulli law with
parameter $\theta$ is $\theta$; $1/4 + 1/2$ is $3/4$; a conjunction with a
false conjunct is false; and reading a field of a state just written
returns what was written. These are
[delta rules](https://en.wikipedia.org/wiki/Lambda_calculus#%CE%B4-reduction):
reductions attached to constants rather than to the structure of terms.

This module gives the delta rules for the constant vocabulary of
Probabilistic Dynamic Semantics (PDS;
[Grove & White, 2025](https://doi.org/10.1007/s11050-025-09244-9)) as one
handler, `primitive_rules`, of the `Delta` effect, and
`normalize_primitives`, which normalizes a term under them. The vocabulary
covers rational arithmetic, the Boolean connectives, conditionals,
Bernoulli and Normal laws and their probabilities, conditioning by
`observe`, binary mixtures, degree maxima, and fields of a record state.
A client with a different vocabulary writes its own handler, and may call
`reduce_primitive` from it for the constants it shares.

## The vocabulary

Constants follow the term constructors of the reference implementation of
PDS: arithmetic constants take a pair, comparisons and connectives are
curried, and laws are constants applied to their parameters. The table lists
each constant with the term shape it reduces in.

| Constant | Shape | Reading |
| --- | --- | --- |
| `add`, `mult` | `app(add, ⟨a, b⟩)` | $a + b$, $a \cdot b$ |
| `neg` | `app(neg, a)` | $-a$ |
| `(∧)`, `(∨)` | `app(app((∧), a), b)` | $a \wedge b$, $a \vee b$ |
| `T`, `F` | constant | true, false |
| `(=)` | `app((=), ⟨a, b⟩)` | $a = b$ |
| `𝟙` | `app(𝟙, a)` | the indicator, $1$ or $0$ |
| `if_then_else` | `app(if_then_else, ⟨⟨c, a⟩, b⟩)` | $a$ if $c$, else $b$ |
| `max` | `app(max, λd. app(app((≥), x), d))` | $\max\{d : x \geq d\} = x$ |
| `Bernoulli` | `app(Bernoulli, θ)` | a law on $\{\mathrm{T}, \mathrm{F}\}$ |
| `Normal` | `app(Normal, ⟨μ, σ⟩)` | a Gaussian law |
| `Logit_normal`, `Truncate` | `app(Logit_normal, ⟨μ, σ⟩)`, `app(app(Truncate, b), m)` | further laws of total mass one |
| `disj` | `app(disj, ⟨⟨w, m⟩, n⟩)` | the mixture $w\,m + (1 - w)\,n$ |
| `observe` | `app(observe, b)` | conditioning on $b$ |
| `Pr` | `app(Pr, m)` | the probability that a law on truth values yields true |
| `Normal_cdf` | `app(app(Normal_cdf, ⟨μ, σ⟩), x)` | $\Phi((x - \mu)/\sigma)$ |
| `#` | constant | an undefined value, a failed observation |
| `lookup`, `update`, `pop`, `push` | binary operators | fields of a record state |

```qvr
import pds_terms as T
open T

define apply_named(name : String, arg : Term) : Term !{} =
    return (binary("app", (con(name) : Term), arg) : Term)

define paired_call(name : String, a : Term, b : Term) : Term !{} =
    apply_named(name, (binary("pair", a, b) : Term))

define disjunction(weight : Term, left : Term, right : Term) : Term !{} =
    apply_named("disj", (binary("pair", (binary("pair", weight, left) : Term), right) : Term))

define named_application(term : Term) : String * Term !{} =
    let application <- binary_of(term, "app")
    if application[0] then
        case application[1] motive => String * Term
            con(name) =>
                return (name, application[2])
            _ =>
                return ("", term)
    else
        return ("", term)
```

`named_application` is the view that every rule below starts from: it
returns the name of the constant at the head of an application and its
argument, or the empty name when the term is not an application of a
constant.

## Arithmetic

Sums and products of two numbers are computed exactly in the rationals.
When only one operand is a number, the identities $0 + x = x$,
$1 \cdot x = x$, and $0 \cdot x = 0$ still apply. A weight of one or zero
thus disappears from the probability of a mixture even when the probability
of a component is not yet known.

```qvr
define pair_arithmetic(op : String, pair : Term) : Reduction !{} =
    let arguments <- binary_of(pair, "pair")
    if not arguments[0] then
        return (Keep() : Reduction)
    else
        let left <- number_of(arguments[1])
        let right <- number_of(arguments[2])
        if op == "add" then
            if left[0] && right[0] then
                let sum <- number(left[1] * right[2] + right[1] * left[2], left[2] * right[2])
                return (Rewrite(sum) : Reduction)
            else
                if left[0] && left[1] == 0 then
                    return (Rewrite(arguments[2]) : Reduction)
                else
                    if right[0] && right[1] == 0 then
                        return (Rewrite(arguments[1]) : Reduction)
                    else
                        return (Keep() : Reduction)
        else
            if left[0] && right[0] then
                let product <- number(left[1] * right[1], left[2] * right[2])
                return (Rewrite(product) : Reduction)
            else
                multiplication_identity(arguments[1], arguments[2], left, right)

define multiplication_identity(a : Term, b : Term, left : Bool * Int * Int, right : Bool * Int * Int) : Reduction !{} =
    if (left[0] && left[1] == 0) || (right[0] && right[1] == 0) then
        return (Rewrite((Number(0, 1) : Term)) : Reduction)
    else
        if left[0] && left[1] == left[2] then
            return (Rewrite(b) : Reduction)
        else
            if right[0] && right[1] == right[2] then
                return (Rewrite(a) : Reduction)
            else
                return (Keep() : Reduction)
```

## Connectives

A truth value is the constant `T` or `F`. A conjunction with a false
conjunct is false and one with a true conjunct is the other conjunct;
dually for disjunction. The rules apply when either operand is known, so a
connective whose other operand still depends on a bound variable reduces
as far as its known operand allows. Equality is decided in one direction
only: $a = b$ becomes `T` when the two terms are identical and otherwise
stays in place, since two distinct constants may denote the same object.

```qvr
define truth(term : Term) : Int !{} =
    case term motive => Int
        con("T") =>
            return 1
        con("F") =>
            return 0
        _ =>
            return 0 - 1

define connective(op : String, left : Term, right : Term) : Reduction !{} =
    let a <- truth(left)
    let b <- truth(right)
    if op == "(∧)" then
        if a == 0 || b == 0 then
            return (Rewrite((con("F") : Term)) : Reduction)
        else
            truth_identity(left, right, a == 1, b == 1)
    else
        if op == "(∨)" then
            if a == 1 || b == 1 then
                return (Rewrite((con("T") : Term)) : Reduction)
            else
                truth_identity(left, right, a == 0, b == 0)
        else
            return (Keep() : Reduction)

define truth_identity(left : Term, right : Term, left_identity : Bool, right_identity : Bool) : Reduction !{} =
    if left_identity then
        return (Rewrite(right) : Reduction)
    else
        if right_identity then
            return (Rewrite(left) : Reduction)
        else
            return (Keep() : Reduction)
```

## Degree maxima

A gradable adjective relates individuals to degrees, and a degree question
asks for the greatest degree $d$ such that $x \geq d$. When the property is
literally $\lambda d.\ x \geq d$ with $x$ not depending on $d$, that maximum
is $x$. `maximum` recognizes this shape and removes the binder, using
`strengthen` to check that $x$ does not mention $d$.

```qvr
define maximum(pred : Term) : Reduction !{} =
    let abstraction <- unary_of(pred, "lam")
    let outer <- binary_of(abstraction[1], "app")
    let inner <- named_application(outer[1])
    let degree <- equal(outer[2], (Variable(0) : Term))
    if abstraction[0] && outer[0] && inner[0] == "(≥)" && degree then
        strengthen(inner[1])
    else
        return (Keep() : Reduction)
```

## Laws and conditioning

The remaining rules concern the monad, here read as a probability monad.
A draw `bind(m, k)` from a law $m$ followed by a continuation $k$ reduces
in four cases:

1. A Bernoulli draw with parameter $\theta$ becomes the mixture of the
   continuation at `T` and at `F`, with weight $\theta$:
   $\mathrm{Bernoulli}(\theta) \mathbin{>\!\!>\!\!=} k \leadsto \mathrm{disj}(\theta, k[\mathrm{T}], k[\mathrm{F}])$.
2. A draw from a mixture distributes over it:
   $\mathrm{disj}(w, m, n) \mathbin{>\!\!>\!\!=} k \leadsto \mathrm{disj}(w, m \mathbin{>\!\!>\!\!=} k, n \mathbin{>\!\!>\!\!=} k)$.
3. A draw from a Normal, logit-normal, or truncated law whose value the
   continuation does not use is dropped. The rule is sound because these
   laws have total mass one: $\int c\ \mathrm{d}m = c$ for any $c$ that does
   not depend on the draw.
4. `observe(T)` passes control to the continuation at the unit value, and
   `observe(F)` fails, yielding `#`.

`choose` evaluates `if_then_else` once its condition is known.

```qvr
define observation(source : Term, continuation : Term) : Reduction !{} =
    let request <- named_application(source)
    if request[0] == "observe" then
        let observed <- truth(request[1])
        if observed == 1 then
            let rest <- instantiate(continuation, (con("unit") : Term))
            return (Rewrite(rest) : Reduction)
        else
            if observed == 0 then
                return (Rewrite((con("#") : Term)) : Reduction)
            else
                return (Keep() : Reduction)
    else
        return (Keep() : Reduction)

define choose(branches : Term) : Reduction !{} =
    let outer <- binary_of(branches, "pair")
    let inner <- binary_of(outer[1], "pair")
    if outer[0] && inner[0] then
        let condition <- truth(inner[1])
        if condition == 1 then
            return (Rewrite(inner[2]) : Reduction)
        else
            if condition == 0 then
                return (Rewrite(outer[2]) : Reduction)
            else
                return (Keep() : Reduction)
    else
        return (Keep() : Reduction)

define distribution_bind(source : Term, continuation : Term) : Reduction !{} =
    let call <- named_application(source)
    if call[0] == "Bernoulli" then
        let left <- instantiate(continuation, (con("T") : Term))
        let right <- instantiate(continuation, (con("F") : Term))
        let result <- disjunction(call[1], left, right)
        return (Rewrite(result) : Reduction)
    else
        if call[0] == "disj" then
            let outer <- binary_of(call[1], "pair")
            let inner <- binary_of(outer[1], "pair")
            if outer[0] && inner[0] then
                let left = (binary("bind", inner[2], continuation) : Term)
                let right = (binary("bind", outer[2], continuation) : Term)
                let result <- disjunction(inner[1], left, right)
                return (Rewrite(result) : Reduction)
            else
                return (Keep() : Reduction)
        else
            if call[0] == "Normal" || call[0] == "Logit_normal" then
                strengthen(continuation)
            else
                let outer <- binary_of(source, "app")
                let truncate <- named_application(outer[1])
                if outer[0] && truncate[0] == "Truncate" then
                    strengthen(continuation)
                else
                    observation(source, continuation)
```

Three rules simplify a mixture once its components are normal. A mixture of
two equal components is that component. A failed component (`#`) drops out,
leaving the other. And when both components begin with the same draw, the
draw is factored out, since the weight does not depend on it:

$$\mathrm{disj}(w, m \mathbin{>\!\!>\!\!=} k, m \mathbin{>\!\!>\!\!=} k') \leadsto m \mathbin{>\!\!>\!\!=} \lambda.\ \mathrm{disj}(\uparrow^1_0 w, k, k').$$

The rule for a failed component renormalizes the mixture in which the
failure occurs. Read as a subprobability, $\mathrm{disj}(w, \#, n)$ has mass
$1 - w$, and the rule returns $n$, its conditional law given that the
observation succeeds. In a nested mixture this conditioning is local to the
inner one:

$$\mathrm{disj}(w, \mathrm{disj}(v, \#, m), n) \leadsto \mathrm{disj}(w, m, n),$$

which keeps the weight $w$ for $m$. Conditioning the whole law on success
would instead give $m$ the weight $w(1 - v)/(1 - wv)$. The two agree when
the failure is at the outermost mixture, and a theory that needs global
conditioning elsewhere has to keep the failed mass and normalize once at the
top, with its own rule for `disj`.

```qvr
define coalesce(weight : Term, left : Term, right : Term) : Reduction !{} =
    let same <- equal(left, right)
    let left_failed <- is_con(left, "#")
    let right_failed <- is_con(right, "#")
    if same || right_failed then
        return (Rewrite(left) : Reduction)
    else
        if left_failed then
            return (Rewrite(right) : Reduction)
        else
            let lbind <- binary_of(left, "bind")
            let rbind <- binary_of(right, "bind")
            let shared <- equal(lbind[1], rbind[1])
            if lbind[0] && rbind[0] && shared then
                let raised <- weaken(weight)
                let body <- disjunction(raised, lbind[2], rbind[2])
                return (Rewrite((binary("bind", lbind[1], body) : Term)) : Reduction)
            else
                return (Keep() : Reduction)
```

## Probabilities

`Pr(m)` is the probability that a law on truth values yields `T`. It is
$1$ or $0$ for $\eta\,\mathrm{T}$ and $\eta\,\mathrm{F}$, $\theta$ for
$\mathrm{Bernoulli}(\theta)$, and for a mixture

$$\Pr(\mathrm{disj}(w, m, n)) = w\,\Pr(m) + (1 - w)\,\Pr(n).$$

For a Normal draw compared with a bound, the probability is a value of the
Gaussian distribution function. For $X$ with mean $\mu$ and standard
deviation $\sigma$,

$$\Pr(X \geq b) = 1 - \Phi\!\left(\frac{b - \mu}{\sigma}\right)
\qquad\text{and}\qquad
\Pr(b \geq X) = \Phi\!\left(\frac{b - \mu}{\sigma}\right).$$

The reduction applies only when the bound $b$ does not depend on the draw,
and it leaves the value of $\Phi$ as the constant `Normal_cdf` applied to its
parameters and the bound.

```qvr
define complement(probability : Term) : Term !{} =
    let negative <- apply_named("neg", probability)
    paired_call("add", (Number(1, 1) : Term), negative)

define probability_of(law : Term) : Reduction !{} =
    let value <- unary_of(law, "ret")
    if value[0] then
        let b <- truth(value[1])
        if b >= 0 then
            return (Rewrite((Number(b, 1) : Term)) : Reduction)
        else
            return (Keep() : Reduction)
    else
        let call <- named_application(law)
        case call[0] motive => Reduction
            "Bernoulli" =>
                return (Rewrite(call[1]) : Reduction)
            "disj" =>
                let outer <- binary_of(call[1], "pair")
                let inner <- binary_of(outer[1], "pair")
                if outer[0] && inner[0] then
                    let p <- apply_named("Pr", inner[2])
                    let q <- apply_named("Pr", outer[2])
                    let remaining <- complement(inner[1])
                    let left <- paired_call("mult", inner[1], p)
                    let right <- paired_call("mult", remaining, q)
                    let total <- paired_call("add", left, right)
                    return (Rewrite(total) : Reduction)
                else
                    return (Keep() : Reduction)
            _ =>
                probability_from_normal(law)

define probability_from_normal(law : Term) : Reduction !{} =
    let draw <- binary_of(law, "bind")
    let normal <- named_application(draw[1])
    let parameters <- binary_of(normal[1], "pair")
    let result <- unary_of(draw[2], "ret")
    let comparison <- binary_of(result[1], "app")
    let order <- named_application(comparison[1])
    if draw[0] && normal[0] == "Normal" && parameters[0] && result[0] && comparison[0] && order[0] == "(≥)" then
        let variable = (Variable(0) : Term)
        let lower <- equal(order[1], variable)
        let upper <- equal(comparison[2], variable)
        if lower then
            normal_cdf(normal[1], comparison[2], true)
        else
            if upper then
                normal_cdf(normal[1], order[1], false)
            else
                return (Keep() : Reduction)
    else
        return (Keep() : Reduction)

define normal_cdf(parameters : Term, bound : Term, tail : Bool) : Reduction !{} =
    let outside <- strengthen(bound)
    case outside motive => Reduction
        Keep =>
            return outside
        Rewrite(value) =>
            let fn <- apply_named("Normal_cdf", parameters)
            let cdf = (binary("app", fn, value) : Term)
            if tail then
                let result <- complement(cdf)
                return (Rewrite(result) : Reduction)
            else
                return (Rewrite(cdf) : Reduction)
```

## Record fields

A state is a record built from an initial value by writes. `update(⟨f, v⟩, s)`
sets the field $f$ of $s$ to $v$; `push(⟨f, v⟩, s)` pushes $v$ onto the
stack held in the field $f$; `lookup(f, s)` reads a field; and `pop(f, s)`
returns the top of a stack field paired with the state without it. The field
is itself a term, so a theory that declares a new field needs no new rule.
The laws of `lookup` and `update` are those of a store
([Plotkin & Power, 2002](https://doi.org/10.1007/3-540-45931-6_24)). For
distinct fields $f \neq g$,

$$\begin{aligned}
\mathsf{lookup}(f, \mathsf{update}(\langle f, v\rangle, s)) &\leadsto v &
\mathsf{lookup}(f, \mathsf{update}(\langle g, v\rangle, s)) &\leadsto \mathsf{lookup}(f, s)\\
\mathsf{update}(\langle f, v\rangle, \mathsf{update}(\langle f, u\rangle, s)) &\leadsto \mathsf{update}(\langle f, v\rangle, s) &
\mathsf{update}(\langle f, \mathsf{lookup}(f, s)\rangle, s) &\leadsto s.
\end{aligned}$$

Stacks obey the analogous law for their top, and a pop that meets a push on
another field $g$ moves past it and rebuilds it on the remaining state:

$$\begin{aligned}
\mathsf{pop}(f, \mathsf{push}(\langle f, v\rangle, s)) &\leadsto \langle v, s\rangle\\
\mathsf{pop}(f, \mathsf{push}(\langle g, v\rangle, s)) &\leadsto
\langle \pi_1\,\mathsf{pop}(f, s),\ \mathsf{push}(\langle g, v\rangle, \pi_2\,\mathsf{pop}(f, s))\rangle.
\end{aligned}$$

Two conventions govern the use of these rules. First, a read passes every
push and a pop passes every update, whatever their fields, so a name should
be used either for a field that holds one value or for a stack. Second, two
fields count as distinct when their terms differ, so fields should be
constants: a field given by a variable could later be instantiated to the
field it was taken to differ from.

```qvr
define read_field(field : Term, state : Term) : Reduction !{} =
    case state motive => Reduction
        binary("update", entry, previous) =>
            let pair <- binary_of(entry, "pair")
            let same <- equal(field, pair[1])
            if pair[0] && same then
                return (Rewrite(pair[2]) : Reduction)
            else
                if pair[0] then
                    return (Rewrite((binary("lookup", field, previous) : Term)) : Reduction)
                else
                    return (Keep() : Reduction)
        binary("push", entry, previous) =>
            return (Rewrite((binary("lookup", field, previous) : Term)) : Reduction)
        _ =>
            return (Keep() : Reduction)

define replace_field(entry : Term, state : Term) : Reduction !{} =
    let requested <- binary_of(entry, "pair")
    let updated <- binary_of(state, "update")
    let previous <- binary_of(updated[1], "pair")
    let same_field <- equal(requested[1], previous[1])
    if requested[0] && updated[0] && previous[0] && same_field then
        return (Rewrite((binary("update", entry, updated[2]) : Term)) : Reduction)
    else
        let read <- binary_of(requested[2], "lookup")
        let same_read <- equal(requested[1], read[1])
        let same_state <- equal(state, read[2])
        if requested[0] && read[0] && same_read && same_state then
            return (Rewrite(state) : Reduction)
        else
            return (Keep() : Reduction)

define pop_field(field : Term, state : Term) : Reduction !{} =
    case state motive => Reduction
        binary("push", entry, previous) =>
            let pair <- binary_of(entry, "pair")
            let same <- equal(field, pair[1])
            if pair[0] && same then
                return (Rewrite((binary("pair", pair[2], previous) : Term)) : Reduction)
            else
                restore_field("push", field, entry, previous)
        binary("update", entry, previous) =>
            restore_field("update", field, entry, previous)
        _ =>
            return (Keep() : Reduction)

define restore_field(operation : String, field : Term, entry : Term, state : Term) : Reduction !{} =
    let popped = (binary("pop", field, state) : Term)
    let head = (unary("fst", popped) : Term)
    let tail = (unary("snd", popped) : Term)
    let restored = (binary(operation, entry, tail) : Term)
    return (Rewrite((binary("pair", head, restored) : Term)) : Reduction)
```

## The handler

`reduce_primitive` dispatches on the shape of a node to the rules above,
and `primitive_rules` is the handler of `Delta` that answers with it.
`normalize_primitives` normalizes a term under these rules without the
extensional laws, which is the normalization a meaning receives before its
probabilities are read.

```qvr
#! The reduction the standard vocabulary assigns to one node.
export define reduce_primitive(term : Term) : Reduction !{} =
    case term motive => Reduction
        binary("lookup", field, state) =>
            read_field(field, state)
        binary("update", entry, state) =>
            replace_field(entry, state)
        binary("pop", field, state) =>
            pop_field(field, state)
        binary("bind", source, cont) =>
            distribution_bind(source, cont)
        _ =>
            reduce_application(term)

define reduce_application(term : Term) : Reduction !{} =
    let call <- named_application(term)
    case call[0] motive => Reduction
        "add" =>
            pair_arithmetic("add", call[1])
        "mult" =>
            pair_arithmetic("mult", call[1])
        "neg" =>
            let value <- number_of(call[1])
            if value[0] then
                return (Rewrite((Number(0 - value[1], value[2]) : Term)) : Reduction)
            else
                return (Keep() : Reduction)
        "if_then_else" =>
            choose(call[1])
        "max" =>
            maximum(call[1])
        "Pr" =>
            probability_of(call[1])
        "disj" =>
            let outer <- binary_of(call[1], "pair")
            let inner <- binary_of(outer[1], "pair")
            if outer[0] && inner[0] then
                coalesce(inner[1], inner[2], outer[2])
            else
                return (Keep() : Reduction)
        "(=)" =>
            let pair <- binary_of(call[1], "pair")
            let same <- equal(pair[1], pair[2])
            if pair[0] && same then
                return (Rewrite((con("T") : Term)) : Reduction)
            else
                return (Keep() : Reduction)
        "𝟙" =>
            let value <- truth(call[1])
            if value >= 0 then
                return (Rewrite((Number(value, 1) : Term)) : Reduction)
            else
                return (Keep() : Reduction)
        _ =>
            let outer <- binary_of(term, "app")
            if outer[0] then
                let left <- named_application(outer[1])
                connective(left[0], left[1], outer[2])
            else
                return (Keep() : Reduction)

#! The handler of `Delta` for the standard vocabulary.
export handler primitive_rules for T.Delta : Term -> Term [coverage=total, forwards=none, implementation=authored]
    return result =>
        return result
    reduce(term : Term) resumes 1 =>
        let result <- reduce_primitive(term)
        resume(result)

#! Normalize `term` under the structural laws without extensionality and
#! the reductions of the standard vocabulary.
export define normalize_primitives(term : Term) : Term !{} =
    handle T.delta with primitive_rules in
        normalize_with_delta(term, false)
```

## Examples

Arithmetic is exact, and the identities apply with one unknown operand:

```qvr
define sum(a : Term, b : Term) : Term !{} =
    paired_call("add", a, b)

define product(a : Term, b : Term) : Term !{} =
    paired_call("mult", a, b)
```

```qvr example
let quarter = number(1, 4)
let half = number(1, 2)
let total = sum(quarter, half)
let scaled = product(Number(1, 1), con("x"))
let cancelled = product(Number(0, 1), con("x"))
expect normalize_primitives(total) == Number(3, 4)
expect normalize_primitives(scaled) == con("x")
expect normalize_primitives(cancelled) == Number(0, 1)
```

The probability of a Bernoulli event conjoined with a certain one is the
Bernoulli parameter. The term is
$\Pr(\mathrm{Bernoulli}(1/3) \mathbin{>\!\!>\!\!=} \lambda b.\ \eta\,(b \wedge \mathrm{T}))$:
the draw becomes a mixture of $\eta\,\mathrm{T}$ and $\eta\,\mathrm{F}$, and
the probability of the mixture is $\tfrac{1}{3} \cdot 1 + \tfrac{2}{3} \cdot 0$.

```qvr
define conjoined_event() : Term !{} =
    let law <- apply_named("Bernoulli", (Number(1, 3) : Term))
    let conjunction = (binary("app", binary("app", con("(∧)"), Variable(0)), con("T")) : Term)
    let draw = (binary("bind", law, unary("ret", conjunction)) : Term)
    apply_named("Pr", draw)
```

```qvr example
let event = conjoined_event()
expect normalize_primitives(event) == Number(1, 3)
```

Observing a false condition fails, and a mixture with a failed component
keeps the other. The second example nests the failed mixture and shows that
the outer weight is unchanged:

```qvr
define failed_branch() : Term !{} =
    let failing = (binary("bind", binary("app", con("observe"), con("F")), unary("ret", con("a"))) : Term)
    let kept = (unary("ret", con("b")) : Term)
    disjunction((Number(1, 2) : Term), failing, kept)

define nested_failure() : Term !{} =
    let inner <- failed_branch()
    disjunction((Number(1, 3) : Term), inner, (unary("ret", con("c")) : Term))

define renormalized() : Term !{} =
    disjunction((Number(1, 3) : Term), (unary("ret", con("b")) : Term), (unary("ret", con("c")) : Term))
```

```qvr example
let mixture = failed_branch()
let nested = nested_failure()
let expected = renormalized()
expect normalize_primitives(mixture) == unary("ret", con("b"))
expect normalize_primitives(nested) == expected
```

The probability that a Normal draw exceeds a fixed bound is the upper tail
of the distribution function:

```qvr
define tail_probability() : Term !{} =
    let parameters = (binary("pair", con("mu"), con("sigma")) : Term)
    let law <- apply_named("Normal", parameters)
    let comparison = (binary("app", binary("app", con("(≥)"), Variable(0)), con("b")) : Term)
    let draw = (binary("bind", law, unary("ret", comparison)) : Term)
    apply_named("Pr", draw)

define upper_tail() : Term !{} =
    let parameters = (binary("pair", con("mu"), con("sigma")) : Term)
    let cdf = (binary("app", binary("app", con("Normal_cdf"), parameters), con("b")) : Term)
    complement(cdf)
```

```qvr example
let tail = tail_probability()
let expected = upper_tail()
expect normalize_primitives(tail) == expected
```

Reading a field after writing it returns the written value, and reading
another field skips the write:

```qvr
define written(field : String) : Term !{} =
    let state = (binary("update", binary("pair", con("topic"), con("jo")), con("s0")) : Term)
    return (binary("lookup", con(field), state) : Term)
```

```qvr example
let same = written("topic")
let other = written("speaker")
expect normalize_primitives(same) == con("jo")
expect normalize_primitives(other) == binary("lookup", con("speaker"), con("s0"))
```

## References

- Grove, J., & White, A. S. (2025). Factivity, presupposition projection, and the role of discrete knowledge in gradient inference judgments. *Natural Language Semantics*, 34(1), 1–45. [doi:10.1007/s11050-025-09244-9](https://doi.org/10.1007/s11050-025-09244-9)
- Plotkin, G., & Power, J. (2002). Notions of computation determine monads. In M. Nielsen & U. Engberg (Eds.), *Foundations of Software Science and Computation Structures* (pp. 342–356). Springer. [doi:10.1007/3-540-45931-6_24](https://doi.org/10.1007/3-540-45931-6_24)
