---
title: "Kleene connectives on propositions over finite worlds"
description: "Lifts the strong and weak Kleene operations world by world to partial propositions, stored as masks of definedness and truth."
---

A formula of the [three-valued logics](../many_valued_logic.qvr.md) takes one value in a valuation. A sentence is
often evaluated at several worlds instead, and then denotes a *partial proposition*: a function from the worlds to the
Kleene values, true at some worlds, false at others, and undefined at the rest. This module gives the operations of
the package's Kleene algebras on such propositions over a finite set of $n$ worlds, world by world, and reads a finite
set of worlds as a finite set of valuations of the logics built by `Mixed`.

## The encoding

Let $W$ be a set of $n$ worlds. Following [Beaver and Krahmer (2001)](https://doi.org/10.1023/A:1008371413822), a
partial proposition $x$ is stored as a pair $(d, t)$ of subsets of $W$: the worlds where it is defined and the worlds
where it is true. It is false on $d \setminus t$ and undefined on $W \setminus d$. Every pair satisfies

$$
t \subseteq d,
$$

so that each function from $W$ to $\{0, \tfrac12, 1\}$ has exactly one representation, and there are $3^n$ of them.
The subsets are stored as Boolean vectors. `encode` and `decode` translate a value to its pair of Booleans and back,
`value_at` reads the value of a partial proposition at a world, and `everywhere` is the partial proposition with one
value at every world.

```qvr
import std.data as D
import many_valued_logic as M

#! A proposition over `n` worlds: the worlds where it is true.
export family Proposition[n : Nat] : Type = Bool[Fin n]

#! A partial proposition: where it is defined, and where it is true. Truth
#! implies definedness.
export family Partial[n : Nat] : Type = Proposition[n] * Proposition[n]

#! A Kleene value as definedness and truth.
export define encode(v : M.Kleene) : Bool * Bool !{} =
    case v
        M.False =>
            return (true, false)
        M.Undefined =>
            return (false, false)
        M.True =>
            return (true, true)

#! The Kleene value with the given definedness and truth.
export define decode(defined : Bool, truth : Bool) : M.Kleene !{} =
    if defined && truth then
        return M.True
    else
        if defined then
            return M.False
        else
            return M.Undefined

#! The value of `x` at world `w`.
export define value_at[n : Nat](x : Partial[n], w : Int) : M.Kleene !{} =
    let (defined, truth) = x
    decode(defined[w], truth[w])

#! The partial proposition with the value `v` at every world.
export define everywhere[n : Nat](v : M.Kleene) : Partial[n] !{} =
    let (d, t) <- encode(v)
    return (for w : Fin n. d, for w : Fin n. t)
```

## Lifting an operation

An operation $\circ$ on the three values lifts to partial propositions world by world, $(x \circ y)(w) = x(w) \circ
y(w)$. Write $x_v$ for the worlds where $x$ takes the value $v$, so that $x_1 = t$, $x_0 = d \setminus t$ and
$x_{1/2} = W \setminus d$ partition $W$. The lifted operation is then

$$
d_{x \circ y} = \bigcup_{a \circ b \neq 1/2} x_a \cap y_b, \qquad t_{x \circ y} = \bigcup_{a \circ b = 1} x_a \cap y_b,
$$

with $a$ and $b$ ranging over the three values, and a unary operation lifts in the same way. Since $a \circ b = 1$
implies $a \circ b \neq \tfrac12$, the result again satisfies $t \subseteq d$. The lifting reads the operation once at
each argument, or each pair of arguments, and needs no table of its own, so `lift_unary` and `lift_binary` take any operation on the
Kleene values, not only those of an algebra.

```qvr
#! The worlds where `x` is false, undefined, and true.
export define classes[n : Nat](x : Partial[n]) : Proposition[n] * Proposition[n] * Proposition[n] !{} =
    let (d, t) = x
    let false_at = for w : Fin n. d[w] && not t[w]
    let undefined_at = for w : Fin n. not d[w]
    let true_at = for w : Fin n. d[w] && t[w]
    return (false_at, undefined_at, true_at)

# The worlds of each class at which the matching mask holds.
define choose[n : Nat](
    false_at : Proposition[n], undefined_at : Proposition[n], true_at : Proposition[n],
    if_false : Proposition[n], if_undefined : Proposition[n], if_true : Proposition[n],
) : Proposition[n] !{} =
    return for w : Fin n. (false_at[w] && if_false[w]) || (undefined_at[w] && if_undefined[w]) || (true_at[w] && if_true[w])

# The image of `x` under the unary operation that sends the false, undefined
# and true values to the given encoded results.
define image[n : Nat](x : Partial[n], on_false : Bool * Bool, on_undefined : Bool * Bool, on_true : Bool * Bool) : Partial[n] !{} =
    let (false_at, undefined_at, true_at) <- classes[n](x)
    let (fd, ft) = on_false
    let (ud, ut) = on_undefined
    let (td, tt) = on_true
    let defined = for w : Fin n. (false_at[w] && fd) || (undefined_at[w] && ud) || (true_at[w] && td)
    let truth = for w : Fin n. (false_at[w] && ft) || (undefined_at[w] && ut) || (true_at[w] && tt)
    return (defined, truth)

#! An operation on one value, lifted world by world.
export define lift_unary[n : Nat](op : M.Kleene -> M.Kleene !{}, x : Partial[n]) : Partial[n] !{} =
    let on_false <- encoded(M.False)
    let on_undefined <- encoded(M.Undefined)
    let on_true <- encoded(M.True)
    image[n](x, on_false, on_undefined, on_true)
where
    define encoded(a : M.Kleene) : Bool * Bool !{} =
        let v <- op(a)
        encode(v)

#! An operation on two values, lifted world by world.
export define lift_binary[n : Nat](op : M.Kleene * M.Kleene -> M.Kleene !{}, x : Partial[n], y : Partial[n]) : Partial[n] !{} =
    let after_false <- after(M.False)
    let after_undefined <- after(M.Undefined)
    let after_true <- after(M.True)
    let (false_at, undefined_at, true_at) <- classes[n](x)
    let (fd, ft) = after_false
    let (ud, ut) = after_undefined
    let (td, tt) = after_true
    let defined <- choose[n](false_at, undefined_at, true_at, fd, ud, td)
    let truth <- choose[n](false_at, undefined_at, true_at, ft, ut, tt)
    return (defined, truth)
where
    define after(a : M.Kleene) : Partial[n] !{} =
        let on_false <- encoded(a, M.False)
        let on_undefined <- encoded(a, M.Undefined)
        let on_true <- encoded(a, M.True)
        image[n](y, on_false, on_undefined, on_true)

    define encoded(a : M.Kleene, b : M.Kleene) : Bool * Bool !{} =
        let v <- op(a, b)
        encode(v)
```

## Connectives

`Propositions(V)` lifts the operations of an algebra $V$ on the Kleene values: `negate`, `conjunct` and `disjunct`
are the lifted `neg`, `conj` and `disj`, and `imply` is the material conditional $x \to y = \neg x \vee y$, since
`TruthValues` has no operation for the conditional. `Strong` lifts the strong Kleene operations and `Weak` the weak
ones. Under both, a conjunction is true exactly where both conjuncts are, $t_{x \wedge y} = t_x \cap t_y$. They differ
in where it is defined: under the strong operations wherever both conjuncts are defined or either is false,

$$
d_{x \wedge y} = (d_x \cap d_y) \cup (d_x \setminus t_x) \cup (d_y \setminus t_y),
$$

and under the weak ones only where both are defined, $d_{x \wedge y} = d_x \cap d_y$.

A *model* over $n$ worlds gives a partial proposition to finitely many atoms and one value at every world to every
other atom, as a `Valuation` does for one world. `denotation` gives each formula of `KleeneFormulas` the partial
proposition it expresses, and `world` gives the valuation of a model at one world. The value of a formula at world $w$
is then its value in the valuation of $w$,

$$
[\![A]\!]_m(w) = [\![A]\!]_{m(w)},
$$

where the right side is the `value` of `Mixed` over the same algebra. A model over $n$ worlds is thus a list of $n$
valuations for K3, LP, ST and TS, with `Strong`, or for Bochvar's logic, with `Weak`.

```qvr
#! Partial propositions for finitely many atoms, and the value of every other
#! atom at every world.
export family Model[n : Nat] : Type = D.List[String * Partial[n]] * M.Kleene

#! The valuation of `m` at world `w`.
export define world[n : Nat](m : Model[n], w : Int) : M.KleeneFormulas.Valuation !{} =
    let (entries, other) = m
    let values <- at(entries)
    return M.KleeneFormulas.Assign(values, other)
where
    define at(rest : D.List[String * Partial[n]]) : D.List[String * M.Kleene] !{} =
        case rest
            D.Nil =>
                return D.Nil
            D.Cons((p, x), more) =>
                let v <- value_at[n](x, w)
                let tail <- at(more)
                return D.Cons((p, v), tail)

#! The operations of an algebra on the Kleene values, lifted to partial
#! propositions over finitely many worlds.
export module Propositions(V : M.TruthValues with family Value = M.Kleene)
    #! The negation of `x`, defined where `x` is.
    export define negate[n : Nat](x : Partial[n]) : Partial[n] !{} =
        lift_unary[n](a -> V.neg(a), x)

    #! The conjunction of `x` and `y`.
    export define conjunct[n : Nat](x : Partial[n], y : Partial[n]) : Partial[n] !{} =
        lift_binary[n](pair -> V.conj(pair[0], pair[1]), x, y)

    #! The disjunction of `x` and `y`.
    export define disjunct[n : Nat](x : Partial[n], y : Partial[n]) : Partial[n] !{} =
        lift_binary[n](pair -> V.disj(pair[0], pair[1]), x, y)

    #! The material conditional from `antecedent` to `consequent`.
    export define imply[n : Nat](antecedent : Partial[n], consequent : Partial[n]) : Partial[n] !{} =
        let not_antecedent <- negate[n](antecedent)
        disjunct[n](not_antecedent, consequent)

    #! The partial proposition that the formula `a` expresses in `m`.
    export define denotation[n : Nat](m : Model[n], a : M.KleeneFormulas.Formula) : Partial[n] !{} =
        case a
            M.KleeneFormulas.Atom(p) =>
                let (entries, other) = m
                find(entries, other, p)
            M.KleeneFormulas.Constant(v) =>
                everywhere[n](v)
            M.KleeneFormulas.Not(x) =>
                let v <- denotation[n](m, x)
                negate[n](v)
            M.KleeneFormulas.And(x, y) =>
                let v <- denotation[n](m, x)
                let w <- denotation[n](m, y)
                conjunct[n](v, w)
            M.KleeneFormulas.Or(x, y) =>
                let v <- denotation[n](m, x)
                let w <- denotation[n](m, y)
                disjunct[n](v, w)
    where
        define find(rest : D.List[String * Partial[n]], other : M.Kleene, name : String) : Partial[n] !{} =
            case rest
                D.Nil =>
                    everywhere[n](other)
                D.Cons((p, x), more) =>
                    if p == name then
                        return x
                    else
                        find(more, other, name)

#! The strong Kleene connectives on partial propositions.
export module Strong = Propositions(M.StrongKleene)

#! The weak Kleene connectives on partial propositions.
export module Weak = Propositions(M.WeakKleene)
```

## Agreement with the algebras

Nine worlds suffice to compare a lifted operation with the operation it lifts: with $x$ and $y$ as below, the pair
$(x(w), y(w))$ runs through all nine pairs of values as $w$ runs through the worlds. At each world, the tests compare
the lifted negation, conjunction, disjunction and conditional with `neg`, `conj` and `disj` of the algebra, and the
denotations of five formulas with their values under `Mixed` in the valuation of that world. They also check that the
lifted disjunction is the De Morgan dual of the lifted conjunction under both algebras.

```qvr
# Takes the values 0, 0, 0, 1/2, 1/2, 1/2, 1, 1, 1 at the nine worlds.
define left() : Partial[9] !{} =
    return ([true, true, true, false, false, false, true, true, true], [false, false, false, false, false, false, true, true, true])

# Takes the values 0, 1/2, 1 three times over.
define right() : Partial[9] !{} =
    return ([true, false, true, true, false, true, true, false, true], [false, false, true, false, false, true, false, false, true])

define nine() : Model[9] !{} =
    let x <- left()
    let y <- right()
    return (D.Cons(("p", x), D.Cons(("q", y), D.Nil)), M.False)

define formulas() : D.List[M.KleeneFormulas.Formula] !{} =
    let p = M.KleeneFormulas.Atom("p")
    let q = M.KleeneFormulas.Atom("q")
    let u = M.KleeneFormulas.Constant(M.Undefined)
    let middle = M.KleeneFormulas.Or(p, M.KleeneFormulas.Not(p))
    let mixed = M.KleeneFormulas.And(M.KleeneFormulas.Or(p, q), M.KleeneFormulas.Not(q))
    let unknown = M.KleeneFormulas.Or(M.KleeneFormulas.And(q, u), M.KleeneFormulas.Atom("r"))
    return D.Cons(p, D.Cons(middle, D.Cons(mixed, D.Cons(unknown, D.Cons(u, D.Nil)))))

module Agreement(V : M.TruthValues with family Value = M.Kleene)
    module P = Propositions(V)
    module Values = M.Mixed(M.KleeneSet, V, M.Strict, M.Strict)

    define connectives_from(w : Int, x : Partial[9], y : Partial[9], lifted : D.List[Partial[9]]) : Bool !{} =
        if w >= 9 then
            return true
        else
            let a <- value_at[9](x, w)
            let b <- value_at[9](y, w)
            let not_a <- V.neg(a)
            let a_and_b <- V.conj(a, b)
            let a_or_b <- V.disj(a, b)
            let a_to_b <- V.disj(not_a, b)
            let expected = D.Cons(not_a, D.Cons(a_and_b, D.Cons(a_or_b, D.Cons(a_to_b, D.Nil))))
            let here <- same_at(w, lifted, expected)
            if here then
                connectives_from(w + 1, x, y, lifted)
            else
                return false

    define same_at(w : Int, lifted : D.List[Partial[9]], expected : D.List[M.Kleene]) : Bool !{} =
        case (lifted, expected)
            (D.Cons(z, more), D.Cons(v, rest)) =>
                let found <- value_at[9](z, w)
                if found == v then
                    same_at(w, more, rest)
                else
                    return false
            _ =>
                return true

    export define connectives() : Bool !{} =
        let x <- left()
        let y <- right()
        let n <- P.negate[9](x)
        let c <- P.conjunct[9](x, y)
        let d <- P.disjunct[9](x, y)
        let i <- P.imply[9](x, y)
        connectives_from(0, x, y, D.Cons(n, D.Cons(c, D.Cons(d, D.Cons(i, D.Nil)))))

    define formula_from(w : Int, m : Model[9], a : M.KleeneFormulas.Formula, z : Partial[9]) : Bool !{} =
        if w >= 9 then
            return true
        else
            let valuation <- world[9](m, w)
            let expected <- Values.value(valuation, a)
            let found <- value_at[9](z, w)
            if found == expected then
                formula_from(w + 1, m, a, z)
            else
                return false

    define formulas_from(m : Model[9], rest : D.List[M.KleeneFormulas.Formula]) : Bool !{} =
        case rest
            D.Nil =>
                return true
            D.Cons(a, more) =>
                let z <- P.denotation[9](m, a)
                let here <- formula_from(0, m, a, z)
                if here then
                    formulas_from(m, more)
                else
                    return false

    export define denotations() : Bool !{} =
        let m <- nine()
        let xs <- formulas()
        formulas_from(m, xs)

    export define disjunction() : Partial[9] !{} =
        let x <- left()
        let y <- right()
        P.disjunct[9](x, y)

    export define dual() : Partial[9] !{} =
        let x <- left()
        let y <- right()
        let not_x <- P.negate[9](x)
        let not_y <- P.negate[9](y)
        let neither <- P.conjunct[9](not_x, not_y)
        P.negate[9](neither)

module StrongAgreement = Agreement(M.StrongKleene)
module WeakAgreement = Agreement(M.WeakKleene)

test "the lifted strong Kleene connectives agree with the algebra at every world" =
    expect StrongAgreement.connectives()

test "the lifted weak Kleene connectives agree with the algebra at every world" =
    expect WeakAgreement.connectives()

test "denotations agree with the values of K3 and Bochvar's logic at every world" =
    expect StrongAgreement.denotations()
    expect WeakAgreement.denotations()

test "the lifted disjunction is the De Morgan dual of the lifted conjunction" =
    expect StrongAgreement.disjunction() == StrongAgreement.dual()
    expect WeakAgreement.disjunction() == WeakAgreement.dual()
```

## Strong and weak conditionals

The two algebras differ where an operand is undefined. Take four worlds, an antecedent $p$ that is true at $w_0$ and
$w_1$ and false at $w_2$ and $w_3$, and a consequent $q$ that is true at $w_0$, false at $w_1$, and undefined where $p$
is false. Under the strong operations, a false antecedent makes $p \to q$ true whatever the value of $q$, so the
conditional is defined at every world. Under the weak operations, it is undefined wherever $q$ is.

```qvr
define antecedent() : Partial[4] !{} =
    return ([true, true, true, true], [true, true, false, false])

define consequent() : Partial[4] !{} =
    return ([true, true, false, false], [true, false, false, false])

define strong_conditional() : Partial[4] !{} =
    let p <- antecedent()
    let q <- consequent()
    Strong.imply[4](p, q)

define weak_conditional() : Partial[4] !{} =
    let p <- antecedent()
    let q <- consequent()
    Weak.imply[4](p, q)
```

```qvr example
expect strong_conditional() == ([true, true, true, true], [true, false, true, true])
expect weak_conditional() == ([true, true, false, false], [true, false, false, false])
```
