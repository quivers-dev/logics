---
title: "Meanings as lambda terms"
description: "Moggi's computational lambda calculus with de Bruijn binders and exact rationals, normalized by structural laws and by reductions supplied for constants."
---

A compositional semantics assigns each expression a meaning and each way of
combining expressions an operation on meanings. When the meanings are
written in a typed lambda calculus, as in
[Montague grammar](https://plato.stanford.edu/entries/montague-semantics/),
the same meaning can be written in many ways:
$(\lambda x.\ \mathit{sleeps}\ x)\ \mathit{jo}$ and
$\mathit{sleeps}\ \mathit{jo}$ denote the same truth value, as do any two
terms that differ only in the names of their bound variables. A program that
compares, stores, or scores meanings thus needs a representation in which
such terms can be brought to one normal form.

This module provides that representation. Its terms are those of the
computational lambda calculus of
[Moggi (1991)](https://doi.org/10.1016/0890-5401(91)90052-4): abstraction,
application, pairs and their projections, and the unit and bind of a
[monad](https://ncatlab.org/nlab/show/monad), together with constants and
exact rational numbers. Binders are
[de Bruijn indices](https://en.wikipedia.org/wiki/De_Bruijn_index)
([de Bruijn, 1972](https://doi.org/10.1016/1385-7258(72)90034-0)), so that
alpha-equivalent terms are equal as values. Normalization applies the
structural laws of the calculus at each node, and an effect lets a client
add reductions of its own constants without changing the normalizer.

We first define the terms and the views a program uses to inspect them. We
then give the operations on binders, the interface through which a client
adds reductions, and the normalizer that applies both kinds of law. The
[state-passing composition](pds_terms/state.qvr.md) of meanings and the
[standard reductions](pds_terms/reductions.qvr.md) of arithmetic, logic, and
probability build on this module.

## Terms

The terms are given by the grammar

$$M ::= i \mid c \mid p/q \mid \mathsf{op}(M) \mid \mathsf{op}(M, M),$$

where $i \geq 0$ is a variable written as its de Bruijn index, $c$ is a named
constant, $p/q$ is a rational number, and $\mathsf{op}$ names an operator.
The operator set is open. Six operators belong to the calculus:

| Operator | Arity | Reading | Binds index 0 in |
| --- | --- | --- | --- |
| `lam` | 1 | $\lambda.\ M$ | its operand |
| `app` | 2 | $M\ N$ | |
| `pair` | 2 | $\langle M, N\rangle$ | |
| `fst`, `snd` | 1 | $\pi_1 M$, $\pi_2 M$ | |
| `ret` | 1 | $\eta\ M$, the unit of the monad | |
| `bind` | 2 | $M \mathbin{>\!\!>\!\!=} \lambda.\ N$ | its second operand |

A closed term of the calculus has no free index. Writing
$\mathrm{fv}(M)$ for the set of free indices of $M$ and
$X - 1 = \{i - 1 : i \in X,\ i > 0\}$ for the effect of passing a binder,

$$\begin{aligned}
\mathrm{fv}(i) &= \{i\}, & \mathrm{fv}(\lambda.\ M) &= \mathrm{fv}(M) - 1, &
\mathrm{fv}(M \mathbin{>\!\!>\!\!=} \lambda.\ N) &= \mathrm{fv}(M) \cup (\mathrm{fv}(N) - 1),
\end{aligned}$$

and every other operator takes the union over its operands.

Any other name denotes a non-binding operator whose meaning the client
defines. The [record operations](pds_terms/reductions.qvr.md#record-fields) `lookup`,
`update`, `push`, and `pop`, for instance, are binary operators that the
normalizer leaves in place until a reduction rewrites them. Because the
binding structure is that of the calculus, a new operator never requires a
change to substitution or shifting.

A constant is a string. Constants in the standard vocabulary are applied to
their arguments by `app`, as in `app(con("neg"), x)`; arithmetic constants
take a pair, and connectives are curried, following the term constructors of
the reference implementation of
[Probabilistic Dynamic Semantics](https://doi.org/10.1007/s11050-025-09244-9).

```qvr
#! A lambda term with de Bruijn indices, named constants, exact rationals,
#! and named unary and binary operators. `lam` binds index 0 in its operand
#! and `bind` binds index 0 in its second operand.
export family Term : Type
    constructor Variable : Int -> Term
    constructor con : String -> Term
    constructor Number : Int * Int -> Term
    constructor unary : String * Term -> Term
    constructor binary : String * Term * Term -> Term
```

## Views

A reduction usually asks whether a term has a particular head and, if so,
what its operands are. A view answers both at once: it returns a flag
together with the operands. When the flag is false the operand positions
hold a placeholder (the term itself when it has a different shape, or the
operands of a node with another operator), so a caller tests the flag
before reading them.

```qvr
#! Whether `term` is the unary operator `wanted`, and its operand.
export define unary_of(term : Term, wanted : String) : Bool * Term !{} =
    case term motive => Bool * Term
        Variable(index) =>
            return (false, term)
        con(name) =>
            return (false, term)
        Number(numerator, denominator) =>
            return (false, term)
        unary(op, body) =>
            return (op == wanted, body)
        binary(op, left, right) =>
            return (false, term)

#! Whether `term` is the binary operator `wanted`, and its two operands.
export define binary_of(term : Term, wanted : String) : Bool * Term * Term !{} =
    case term motive => Bool * Term * Term
        Variable(index) =>
            return (false, term, term)
        con(name) =>
            return (false, term, term)
        Number(numerator, denominator) =>
            return (false, term, term)
        unary(op, body) =>
            return (false, term, term)
        binary(op, left, right) =>
            return (op == wanted, left, right)

#! Whether `term` is the variable with index `wanted`.
export define is_var(term : Term, wanted : Int) : Bool !{} =
    case term motive => Bool
        Variable(index) =>
            return index == wanted
        con(name) =>
            return false
        Number(numerator, denominator) =>
            return false
        unary(op, body) =>
            return false
        binary(op, left, right) =>
            return false

#! Whether `term` is the constant `wanted`.
export define is_con(term : Term, wanted : String) : Bool !{} =
    case term motive => Bool
        Variable(index) =>
            return false
        con(name) =>
            return name == wanted
        Number(numerator, denominator) =>
            return false
        unary(op, body) =>
            return false
        binary(op, left, right) =>
            return false
```

```qvr
define mismatched_flag() : Bool !{} =
    let view <- unary_of(unary("fst", con("p")), "snd")
    return view[0]
```

```qvr example
expect unary_of(unary("fst", con("p")), "fst") == (true, con("p"))
expect not mismatched_flag()
expect unary_of(con("p"), "fst") == (false, con("p"))
expect binary_of(binary("app", con("f"), con("a")), "app") == (true, con("f"), con("a"))
expect is_var(Variable(2), 2)
expect not is_con(Variable(0), "x")
```

## Exact numbers

Probabilities and degrees enter meanings as numbers, and two meanings that
assign the same probability must compare equal. A floating-point literal
cannot guarantee that, and it cannot serve as a structural key when
readings are grouped by their normal forms. Numbers are thus rationals
$p/q$ kept in lowest terms with a positive denominator, so that each rational
has exactly one representation. `number` performs the reduction. A zero
denominator yields the constant `#`, which the [standard
reductions](pds_terms/reductions.qvr.md) use for an undefined value.

```qvr
#! The rational numerator / denominator in lowest terms with a positive
#! denominator, or the undefined constant `#` when the denominator is 0.
export define number(numerator : Int, denominator : Int) : Term !{} =
    if denominator == 0 then
        return (con("#") : Term)
    else
        let divisor <- gcd(abs(numerator), abs(denominator))
        let sign = 1 - 2 * int(denominator < 0)
        return (Number(numerator / divisor * sign, abs(denominator) / divisor) : Term)

define gcd(a : Int, b : Int) : Int !{} =
    if b == 0 then
        return a
    else
        gcd(b, a % b)

#! Whether `term` is a number, with its numerator and denominator. A term
#! that is not a number yields `(false, 0, 1)`.
export define number_of(term : Term) : Bool * Int * Int !{} =
    case term motive => Bool * Int * Int
        Number(numerator, denominator) =>
            return (true, numerator, denominator)
        _ =>
            return (false, 0, 1)
```

```qvr example
expect number(6, -4) == Number(-3, 2)
expect number(0, 5) == Number(0, 1)
expect number(1, 0) == con("#")
expect number_of(number(2, 4)) == (true, 1, 2)
```

## Equality

With de Bruijn indices, alpha-equivalence is structural equality. `equal`
compares two terms node by node; it is the equality that reductions use to
recognize, for instance, that both branches of a choice are the same law.

```qvr
#! Structural equality of two terms, which is alpha-equivalence.
export define equal(term : Term, other : Term) : Bool !{} =
    case term motive => Bool
        Variable(index) =>
            is_var(other, index)
        con(name) =>
            is_con(other, name)
        Number(numerator, denominator) =>
            let observed <- number_of(other)
            return observed[0] && observed[1] == numerator && observed[2] == denominator
        unary(op, body) =>
            let view <- unary_of(other, op)
            if view[0] then
                equal(body, view[1])
            else
                return false
        binary(op, left, right) =>
            let view <- binary_of(other, op)
            if view[0] then
                let same <- equal(left, view[1])
                if same then
                    equal(right, view[2])
                else
                    return false
            else
                return false
```

```qvr example
expect equal(unary("lam", Variable(0)), unary("lam", Variable(0)))
expect not equal(unary("lam", Variable(0)), unary("lam", Variable(1)))
expect equal(number(2, 4), number(1, 2))
```

## Binders

Two operations on free variables underlie every reduction that crosses a
binder ([de Bruijn, 1972](https://doi.org/10.1016/1385-7258(72)90034-0)).
The first, `shift`, adds $d$ to every free index at or above a cutoff $c$,
and the cutoff rises by one under a binder:

$$\uparrow^d_c i = \begin{cases} i & i < c\\ i + d & i \geq c\end{cases}
\qquad
\uparrow^d_c(\lambda.\ M) = \lambda.\ \uparrow^d_{c+1} M.$$

The second, `substitute`, replaces the variable with index $k$ by a term $N$.
We write it $M[k := N]$. Under a binder the target index rises by one, and
$N$ is shifted by one so that its own free variables keep pointing outside:

$$i[k := N] = \begin{cases} N & i = k\\ i & i \neq k\end{cases}
\qquad
(\lambda.\ M)[k := N] = \lambda.\ M[k+1 := \uparrow^1_0 N].$$

The same clauses apply to the continuation of `bind`, which is the only
other binding position. Beta reduction then instantiates the body of an
abstraction at its argument,

$$(\lambda.\ M)\ N \leadsto M[N] := \uparrow^{-1}_0\big(M[0 := \uparrow^1_0 N]\big).$$

This is `instantiate`. The inner shift protects the free variables of $N$
while the binder is still present, and the outer shift closes the gap left
when the binder is removed. `weaken` is $\uparrow^1_0$, which moves a term
under one new binder.

```qvr
#! Add `delta` to every free index of `term` at or above `cutoff`.
export define shift(term : Term, delta : Int, cutoff : Int) : Term !{} =
    case term motive => Term
        Variable(index) =>
            if index < cutoff then
                return term
            else
                return (Variable(index + delta) : Term)
        con(name) =>
            return term
        Number(numerator, denominator) =>
            return term
        unary(op, body) =>
            let moved <- shift(body, delta, cutoff + int(op == "lam"))
            return (unary(op, moved) : Term)
        binary(op, left, right) =>
            let moved_left <- shift(left, delta, cutoff)
            let moved_right <- shift(right, delta, cutoff + int(op == "bind"))
            return (binary(op, moved_left, moved_right) : Term)

define raise_under(binds : Bool, term : Term) : Term !{} =
    if binds then
        shift(term, 1, 0)
    else
        return term

#! Substitute `replacement` for the variable `position` in `term`.
export define substitute(term : Term, position : Int, replacement : Term) : Term !{} =
    case term motive => Term
        Variable(index) =>
            if index == position then
                return replacement
            else
                return term
        con(name) =>
            return term
        Number(numerator, denominator) =>
            return term
        unary(op, body) =>
            let raised <- raise_under(op == "lam", replacement)
            let chosen <- substitute(body, position + int(op == "lam"), raised)
            return (unary(op, chosen) : Term)
        binary(op, left, right) =>
            let chosen_left <- substitute(left, position, replacement)
            let raised <- raise_under(op == "bind", replacement)
            let chosen_right <- substitute(right, position + int(op == "bind"), raised)
            return (binary(op, chosen_left, chosen_right) : Term)

#! Whether the variable `position` occurs free in `term`.
export define occurs(term : Term, position : Int) : Bool !{} =
    case term motive => Bool
        Variable(index) =>
            return index == position
        con(name) =>
            return false
        Number(numerator, denominator) =>
            return false
        unary(op, body) =>
            occurs(body, position + int(op == "lam"))
        binary(op, left, right) =>
            let in_left <- occurs(left, position)
            let in_right <- occurs(right, position + int(op == "bind"))
            return in_left || in_right

#! Substitute `argument` for index 0 of the scope of a binder and remove
#! the binder.
export define instantiate(scope : Term, argument : Term) : Term !{} =
    let raised <- shift(argument, 1, 0)
    let filled <- substitute(scope, 0, raised)
    shift(filled, 0 - 1, 0)

#! Move `term` under one new binder.
export define weaken(term : Term) : Term !{} =
    shift(term, 1, 0)
```

The first example below substitutes under an abstraction: the free variable
0 of the replacement becomes 1 inside the binder, so it is not captured. The
second instantiates the body of $\lambda.\ \lambda.\ 1$, the first projection
of curried pairs, at a constant.

```qvr example
expect substitute(unary("lam", Variable(1)), 0, Variable(0)) == unary("lam", Variable(1))
expect instantiate(unary("lam", Variable(1)), con("a")) == unary("lam", con("a"))
expect occurs(binary("bind", con("m"), Variable(1)), 0)
expect not occurs(binary("bind", con("m"), Variable(0)), 0)
expect weaken(binary("app", Variable(0), con("c"))) == binary("app", Variable(1), con("c"))
```

<a id="reductions-supplied-by-a-client"></a>

## Reductions defined by a client

A semantic theory adds constants, and with them laws: $1/2 + 1/4$ is $3/4$,
the probability of a Bernoulli event is its parameter, and reading a field
just written returns the written value. Different theories need different
laws of this kind. The normalizer thus asks an effect, `Delta`, for a reduction at each node after the
structural rules have run there. The handler answers `Keep` to leave the
node alone or `Rewrite(t)` to replace it with `t`, which the normalizer then
normalizes in turn, children included. This is the
[delta reduction](https://en.wikipedia.org/wiki/Lambda_calculus#%CE%B4-reduction)
of a calculus with constants, with the rules given by a handler.

`strengthen` is the reduction that removes a binder whose variable is
absent, which several laws of the [standard
reductions](pds_terms/reductions.qvr.md) need: a draw whose value the
continuation ignores can be dropped when the law has total mass one.

```qvr
#! A reduction at one node: keep it, or rewrite it to another term.
export family Reduction : Type
    constructor Keep : Reduction
    constructor Rewrite : Term -> Reduction

#! Remove one binder from `scope` if its variable does not occur.
export define strengthen(scope : Term) : Reduction !{} =
    let bound <- occurs(scope, 0)
    if bound then
        return (Keep() : Reduction)
    else
        let outside <- shift(scope, 0 - 1, 0)
        return (Rewrite(outside) : Reduction)

#! The reductions a client supplies, asked at each node after the
#! structural rules.
export effect Delta
    reduce : Term -> Reduction

#! The instance through which the normalizer asks for client reductions.
export instance delta : Delta
```

```qvr example
expect strengthen(con("c")) == Rewrite(con("c"))
expect strengthen(Variable(0)) == Keep()
expect strengthen(Variable(3)) == Rewrite(Variable(2))
```

## Normalization

The structural laws are the oriented equations of the calculus:

$$\begin{aligned}
(\lambda.\ M)\ N &\leadsto M[N] & \pi_1\langle M, N\rangle &\leadsto M & \pi_2\langle M, N\rangle &\leadsto N\\
\eta\,M \mathbin{>\!\!>\!\!=} \lambda.\ N &\leadsto N[M] & (L \mathbin{>\!\!>\!\!=} \lambda.\ M) \mathbin{>\!\!>\!\!=} \lambda.\ N &\leadsto L \mathbin{>\!\!>\!\!=} \lambda.\ (M \mathbin{>\!\!>\!\!=} \lambda.\ \uparrow^1_1 N)
\end{aligned}$$

The first row is beta reduction and the pair projections; the second is the
left unit and associativity of the monad. With extensionality on, three
further laws apply: eta, $\lambda.\ M\ 0 \leadsto \uparrow^{-1}_0 M$ when
$0 \notin \mathrm{fv}(M)$; surjective pairing,
$\langle \pi_1 M, \pi_2 M\rangle \leadsto M$; and the right unit of the
monad, $M \mathbin{>\!\!>\!\!=} \lambda.\ \eta\ 0 \leadsto M$.

Normalization proceeds node by node. At a binary node the left operand is
normalized first, and a redex formed by it and the unnormalized right
operand is contracted before the right operand is visited. An argument is
thus normalized only in the places where it lands, and not at all when the
abstraction discards it. At every other node the operands are normalized and
the node is then simplified. `normalize` applies all of these laws,
`beta_normal` omits the extensional ones, and `normalize_with_delta` also
asks `Delta` at every node.

The normalizer does not check types, and the untyped calculus has terms
without a normal form: $(\lambda.\ 0\ 0)\ (\lambda.\ 0\ 0)$ contracts to
itself, and normalizing it does not terminate. [Type
inference](pds_terms/typing.qvr.md) rejects such a term, since
self-application fails the occurs check. A client's `Delta` rules carry their
own termination condition, because each `Rewrite` is normalized again: a
rule that answers $t$ with a term that reduces back to $t$ runs forever.

`normalize` and `beta_normal` need no handler, so they can be called from
code that must be pure, such as the computation of a key that groups
readings by their normal forms. The two traversals share the reduction
steps below and differ only in whether they perform `Delta`.

```qvr
#! Normalize `term` with the structural laws, asking `Delta` for a
#! reduction at every node. `eta` enables the extensional laws.
export define normalize_with_delta(term : Term, eta : Bool) : Term !{delta} =
    let structural <- normalize_node(term, eta)
    let reduction <- perform delta.reduce(structural)
    case reduction motive => Term
        Keep =>
            return structural
        Rewrite(replacement) =>
            normalize_with_delta(replacement, eta)

#! The normal form of `term` under the structural laws, extensional ones
#! included.
export define normalize(term : Term) : Term !{} =
    normalize_structural(term, true)

#! The normal form of `term` under beta reduction, the projections, and
#! the left unit and associativity of the monad.
export define beta_normal(term : Term) : Term !{} =
    normalize_structural(term, false)

define normalize_structural(term : Term, eta : Bool) : Term !{} =
    case term motive => Term
        unary(op, body) =>
            let inner <- normalize_structural(body, eta)
            normal_unary(op, inner, eta)
        binary(op, left, right) =>
            let first <- normalize_structural(left, eta)
            let step <- reduce_binary(op, first, right)
            case step motive => Term
                Rewrite(replacement) =>
                    normalize_structural(replacement, eta)
                Keep =>
                    let second <- normalize_structural(right, eta)
                    normal_binary(op, first, second, eta)
        _ =>
            return term

define normalize_node(term : Term, eta : Bool) : Term !{delta} =
    case term motive => Term
        unary(op, body) =>
            let inner <- normalize_with_delta(body, eta)
            normal_unary(op, inner, eta)
        binary(op, left, right) =>
            let first <- normalize_with_delta(left, eta)
            let step <- reduce_binary(op, first, right)
            case step motive => Term
                Rewrite(replacement) =>
                    normalize_with_delta(replacement, eta)
                Keep =>
                    let second <- normalize_with_delta(right, eta)
                    normal_binary(op, first, second, eta)
        _ =>
            return term
```

The node-level steps follow. `reduce_binary` contracts beta, left-unit, and
associativity redexes, whose right operand need not be normal yet;
`normal_unary` and `normal_binary` simplify a node whose operands are
already normal.

```qvr
define normal_unary(op : String, inner : Term, eta : Bool) : Term !{} =
    if op == "lam" && eta then
        contract_eta(inner)
    else
        if op == "fst" || op == "snd" then
            let pair <- binary_of(inner, "pair")
            if pair[0] then
                if op == "fst" then
                    return pair[1]
                else
                    return pair[2]
            else
                return (unary(op, inner) : Term)
        else
            return (unary(op, inner) : Term)

define normal_binary(op : String, first : Term, second : Term, eta : Bool) : Term !{} =
    if op == "pair" && eta then
        contract_pair(first, second)
    else
        if op == "bind" && eta then
            let result <- unary_of(second, "ret")
            let identity <- is_var(result[1], 0)
            if result[0] && identity then
                return first
            else
                return (binary(op, first, second) : Term)
        else
            return (binary(op, first, second) : Term)

define reduce_binary(op : String, first : Term, right : Term) : Reduction !{} =
    if op == "app" then
        let abstraction <- unary_of(first, "lam")
        if abstraction[0] then
            let reduced <- instantiate(abstraction[1], right)
            return (Rewrite(reduced) : Reduction)
        else
            return (Keep() : Reduction)
    else
        if op == "bind" then
            let returned <- unary_of(first, "ret")
            if returned[0] then
                let reduced <- instantiate(right, returned[1])
                return (Rewrite(reduced) : Reduction)
            else
                let nested <- binary_of(first, "bind")
                if nested[0] then
                    let moved <- shift(right, 1, 1)
                    let inner = (binary("bind", nested[2], moved) : Term)
                    let reassociated = (binary("bind", nested[1], inner) : Term)
                    return (Rewrite(reassociated) : Reduction)
                else
                    return (Keep() : Reduction)
        else
            return (Keep() : Reduction)

define contract_eta(body : Term) : Term !{} =
    let abstraction = (unary("lam", body) : Term)
    let call <- binary_of(body, "app")
    if call[0] then
        let bound <- is_var(call[2], 0)
        if bound then
            let captured <- occurs(call[1], 0)
            if captured then
                return abstraction
            else
                shift(call[1], 0 - 1, 0)
        else
            return abstraction
    else
        return abstraction

define contract_pair(first : Term, second : Term) : Term !{} =
    let pair = (binary("pair", first, second) : Term)
    let left <- unary_of(first, "fst")
    let right <- unary_of(second, "snd")
    if left[0] && right[0] then
        let same <- equal(left[1], right[1])
        if same then
            return left[1]
        else
            return pair
    else
        return pair
```

The examples exercise each law. Beta reduction of
$(\lambda.\ \mathit{sleeps}\ 0)\ \mathit{jo}$ gives $\mathit{sleeps}\ \mathit{jo}$;
the projection of a pair returns its component; the left unit substitutes
the returned value into the continuation; and associativity moves a nested
bind to the right, shifting the outer continuation past the new binder. The
last two examples show what `beta_normal` leaves alone: the eta redex
$\lambda.\ f\ 0$ and the right-unit redex.

```qvr example
expect normalize(binary("app", unary("lam", binary("app", con("sleeps"), Variable(0))), con("jo"))) == binary("app", con("sleeps"), con("jo"))
expect normalize(unary("fst", binary("pair", con("a"), con("b")))) == con("a")
expect normalize(binary("bind", unary("ret", con("a")), unary("ret", binary("pair", Variable(0), Variable(0))))) == unary("ret", binary("pair", con("a"), con("a")))
expect normalize(binary("bind", binary("bind", con("m"), con("n")), Variable(1))) == binary("bind", con("m"), binary("bind", con("n"), Variable(2)))
expect normalize(unary("lam", binary("app", con("f"), Variable(0)))) == con("f")
expect beta_normal(unary("lam", binary("app", con("f"), Variable(0)))) == unary("lam", binary("app", con("f"), Variable(0)))
expect normalize(binary("bind", con("m"), unary("ret", Variable(0)))) == con("m")
expect normalize(binary("pair", unary("fst", con("p")), unary("snd", con("p")))) == con("p")
```

A handler of `Delta` adds laws for constants. The handler below rewrites
`app(con("double"), n)` to the number $2n$ when $n$ is a number. Since the
normalizer asks after the operands are normal, the argument of `double` has
already been reduced when the handler sees it.

```qvr
handler doubling for Delta : Term -> Term [coverage=total, forwards=none, implementation=authored]
    return result =>
        return result
    reduce(term : Term) resumes 1 =>
        let call <- binary_of(term, "app")
        let head <- is_con(call[1], "double")
        let value <- number_of(call[2])
        if call[0] && head && value[0] then
            let doubled <- number(2 * value[1], value[2])
            resume((Rewrite(doubled) : Reduction))
        else
            resume((Keep() : Reduction))

define double_after_beta() : Term !{} =
    let term = (binary("app", con("double"), binary("app", unary("lam", Variable(0)), Number(3, 4))) : Term)
    handle delta with doubling in
        normalize_with_delta(term, false)
```

```qvr example
expect double_after_beta() == Number(3, 2)
```

## References

- de Bruijn, N. G. (1972). Lambda calculus notation with nameless dummies, a tool for automatic formula manipulation, with application to the Church-Rosser theorem. *Indagationes Mathematicae (Proceedings)*, 75(5), 381–392. [doi:10.1016/1385-7258(72)90034-0](https://doi.org/10.1016/1385-7258(72)90034-0)
- Grove, J., & White, A. S. (2025). Factivity, presupposition projection, and the role of discrete knowledge in gradient inference judgments. *Natural Language Semantics*, 34(1), 1–45. [doi:10.1007/s11050-025-09244-9](https://doi.org/10.1007/s11050-025-09244-9)
- Moggi, E. (1991). Notions of computation and monads. *Information and Computation*, 93(1), 55–92. [doi:10.1016/0890-5401(91)90052-4](https://doi.org/10.1016/0890-5401(91)90052-4)
