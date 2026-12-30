---
title: "Kleene connectives on propositions over finite worlds"
description: "Lifts the strong and weak Kleene operations world by world to partial propositions, stored as masks of definedness and truth."
---

A formula of the [three-valued logics](../many_valued_logic.qvr.md) takes one value in a valuation, but a sentence evaluated at several worlds needs a value at each of them. Such a sentence denotes a *partial proposition*: a function from the worlds to the Kleene values, which is true at some worlds, false at others, and undefined at the rest. On partial propositions in the analysis of presupposition, see [Beaver and Krahmer (2001)](https://doi.org/10.1023/A:1008371413822).

This module applies the strong and weak Kleene operations of the package to partial propositions over a finite set of $n$ worlds, world by world. It also relates partial propositions to the valuations of the logics built by `Mixed`, by reading a model over $n$ worlds as $n$ valuations. The number of worlds is a static dimension, and each operation is specialized at the dimension it uses.

## The encoding

Let $W$ be a set of $n$ worlds. We store a partial proposition $x$ as a pair $(d, t)$ of subsets of $W$: the worlds where it is defined and the worlds where it is true. It is false on $d \setminus t$ and undefined on $W \setminus d$. Every pair satisfies

$$
t \subseteq d,
$$

so that each function from $W$ to $\{0, \tfrac12, 1\}$ has exactly one representation, and there are $3^n$ of them. The subsets are stored as Boolean vectors of length $n$.

The type `Partial[n]` does not enforce $t \subseteq d$. The operations below read a world that is outside $d$ as undefined whatever the entry of $t$ at that world, and every partial proposition they return satisfies the condition.

`normalize[n](x)` returns $(d, d \wedge t)$, which makes $t$ false at every world outside $d$. Two values of `Partial[n]` denote the same partial proposition exactly when their normalizations are equal, and so `==` on normalized values decides whether they denote the same partial proposition.

Four exported operations move between values and pairs. `encode` and `decode` translate a Kleene value to its pair of Booleans and back, with `decode(false, true)` returning the undefined value. `value_at[n](x, w)` reads the value of a partial proposition at the world with index `w`, which the caller must keep within $0, \dots, n - 1$. `everywhere[n](v)` is the partial proposition with the value `v` at every world.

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

#! The pair with the same definedness and with truth cleared wherever the
#! proposition is undefined, so that truth implies definedness.
export define normalize[n : Nat](x : Partial[n]) : Partial[n] !{} =
    let (d, t) = x
    return (d, for w : Fin n. d[w] && t[w])

#! The partial proposition with the value `v` at every world.
export define everywhere[n : Nat](v : M.Kleene) : Partial[n] !{} =
    let (d, t) <- encode(v)
    return (for w : Fin n. d, for w : Fin n. t)
```

## Lifting an operation

An operation $\circ$ on the three values lifts to partial propositions world by world, $(x \circ y)(w) = x(w) \circ
y(w)$. We write $x_v$ for the worlds where $x$ takes the value $v$, so that $x_1 = t$, $x_0 = d \setminus t$ and
$x_{1/2} = W \setminus d$ partition $W$. The lifted operation is then

$$
d_{x \circ y} = \bigcup_{a \circ b \neq 1/2} x_a \cap y_b, \qquad t_{x \circ y} = \bigcup_{a \circ b = 1} x_a \cap y_b,
$$

with $a$ and $b$ ranging over the three values, and a unary operation lifts in the same way. Since $a \circ b = 1$ implies $a \circ b \neq \tfrac12$, the result again satisfies $t \subseteq d$.

`classes[n](x)` returns the three sets $x_0$, $x_{1/2}$, and $x_1$, in that order. `lift_unary[n](op, x)` and `lift_binary[n](op, x, y)` implement the displayed equations. The lifting calls the operation once at each value, or once at each of the nine pairs of values, and needs no table of its own. Thus `lift_unary` and `lift_binary` accept any pure operation on the Kleene values, including one that belongs to no algebra of the package.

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

The functor `Propositions(V)` lifts the operations of an algebra $V$ on the Kleene values. `negate`, `conjunct`, and `disjunct` are the lifted `neg`, `conj`, and `disj`. `imply` is the material conditional $x \to y = \neg x \vee y$, since `TruthValues` has no operation for the conditional. `Strong` is the functor applied to the strong Kleene operations and `Weak` is the functor applied to the weak ones.

Under both algebras, a conjunction is true exactly where both conjuncts are, $t_{x \wedge y} = t_x \cap t_y$. The two differ in where the conjunction is defined. Under the strong operations it is defined wherever both conjuncts are defined or either is false,

$$
d_{x \wedge y} = (d_x \cap d_y) \cup (d_x \setminus t_x) \cup (d_y \setminus t_y),
$$

and under the weak ones only where both are defined, $d_{x \wedge y} = d_x \cap d_y$.

A *model* over $n$ worlds, of type `Model[n]`, gives a partial proposition to finitely many atoms and one value at every world to every other atom, as a `Valuation` does for one world. `denotation[n](m, a)` returns the partial proposition that the formula `a` of `KleeneFormulas` expresses in `m`, and `world[n](m, w)` returns the valuation of `m` at the world with index `w`. Both read the first entry listed for an atom. The value of a formula at world $w$ is then its value in the valuation of $w$,

$$
[\![A]\!]_m(w) = [\![A]\!]_{m(w)},
$$

where the right side is the `value` of `Mixed` over the same algebra. A model over $n$ worlds thus determines $n$ valuations, for K3, LP, ST, and TS when it is read with `Strong`, and for Bochvar's logic when it is read with `Weak`. The package does not prove the displayed equation. The tests in the next section check it for five formulas in one model over nine worlds.

```qvr
#! Partial propositions for finitely many atoms, and the value of every other
#! atom at every world.
export family Model[n : Nat] : Type = D.List[String * Partial[n]] * M.Kleene

#! The valuation of `m` at world `w`.
export define world[n : Nat](m : Model[n], w : Int) : M.KleeneFormulas.Valuation !{} =
    let (entries, other) = m
    let values <- D.List.map[String * Partial[n], String * M.Kleene](at, entries)
    return M.KleeneFormulas.Assign(values, other)
where
    define at(entry : String * Partial[n]) : String * M.Kleene !{} =
        let (p, x) = entry
        let v <- value_at[n](x, w)
        return (p, v)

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
        M.KleeneFormulas.Formula.fold[Partial[n]](atom, constant, negation, conjunction, disjunction, a)
    where
        define atom(p : String) : Partial[n] !{} =
            let (entries, other) = m
            let found <- D.lookup[String, Partial[n]](D.eq_string, p, entries)
            case found
                D.Some(x) =>
                    return x
                D.None =>
                    everywhere[n](other)
        define constant(v : M.Kleene) : Partial[n] !{} =
            everywhere[n](v)
        define negation(x : Partial[n]) : Partial[n] !{} =
            negate[n](x)
        define conjunction(x : Partial[n], y : Partial[n]) : Partial[n] !{} =
            conjunct[n](x, y)
        define disjunction(x : Partial[n], y : Partial[n]) : Partial[n] !{} =
            disjunct[n](x, y)

#! The strong Kleene connectives on partial propositions.
export module Strong = Propositions(M.StrongKleene)

#! The weak Kleene connectives on partial propositions.
export module Weak = Propositions(M.WeakKleene)
```

## Agreement with the algebras

Nine worlds suffice to compare a lifted binary operation with the operation it lifts. With $x$ and $y$ as defined below, the pair $(x(w), y(w))$ runs through all nine pairs of values as $w$ runs through the worlds, and so agreement at every world is agreement on the whole table. The tests make four kinds of comparison, of which the first, second, and fourth are made under both the strong and the weak algebra.

1. At each world, the lifted negation, conjunction, disjunction, and conditional of $x$ and $y$ have the values that `neg`, `conj`, and `disj` of the algebra give at that world.
2. At each world, the denotations of five formulas in a model that assigns $x$ to $p$ and $y$ to $q$ equal their values under `Mixed` in the valuation of that world. One of the five formulas contains an atom that the model does not list and the constant for the undefined value.
3. Each Kleene value is recovered by `decode` from its encoding, and the encoding has truth only with definedness. Conversely, encoding the value decoded from any of the four pairs of Booleans gives the normalization of that pair, and `normalize` identifies the two encodings of an undefined world. A further expectation of the same test checks that `normalize` clears truth only outside definedness, so that a true world and a false world stay distinct.
4. The lifted disjunction of $x$ and $y$ equals the De Morgan dual of their lifted conjunction.

The first, second, and fourth comparisons are stated once, in the functor `Agreement(V)`, and its two applications, `StrongAgreement` and `WeakAgreement`, run them under each algebra. The third concerns only the encoding of a Kleene value, and so it is stated outside the functor. The comparisons run over the worlds with `all` from the standard library, and `denotation` is the derived fold of the formula into the lifted operations.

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

    define connectives_at(x : Partial[9], y : Partial[9], lifted : D.List[Partial[9]]) : Bool !{} =
        let worlds <- D.range(0, 9)
        D.all[Int](agrees, worlds)
    where
        define agrees(w : Int) : Bool !{} =
            let a <- value_at[9](x, w)
            let b <- value_at[9](y, w)
            let not_a <- V.neg(a)
            let a_and_b <- V.conj(a, b)
            let a_or_b <- V.disj(a, b)
            let a_to_b <- V.disj(not_a, b)
            let expected = D.Cons(not_a, D.Cons(a_and_b, D.Cons(a_or_b, D.Cons(a_to_b, D.Nil))))
            let rows <- D.zip[Partial[9], M.Kleene](lifted, expected)
            D.all[Partial[9] * M.Kleene](same, rows)
        where
            define same(row : Partial[9] * M.Kleene) : Bool !{} =
                let (z, v) = row
                let found <- value_at[9](z, w)
                return found == v

    define connectives() : Bool !{} =
        let x <- left()
        let y <- right()
        let n <- P.negate[9](x)
        let c <- P.conjunct[9](x, y)
        let d <- P.disjunct[9](x, y)
        let i <- P.imply[9](x, y)
        connectives_at(x, y, D.Cons(n, D.Cons(c, D.Cons(d, D.Cons(i, D.Nil)))))

    define formulas_agree(m : Model[9], xs : D.List[M.KleeneFormulas.Formula]) : Bool !{} =
        D.all[M.KleeneFormulas.Formula](agrees, xs)
    where
        define agrees(a : M.KleeneFormulas.Formula) : Bool !{} =
            let denotation <- P.denotation[9](m, a)
            agrees_at_worlds(a, denotation)

        define agrees_at_worlds(a : M.KleeneFormulas.Formula, denotation : Partial[9]) : Bool !{} =
            let worlds <- D.range(0, 9)
            D.all[Int](at, worlds)
        where
            define at(w : Int) : Bool !{} =
                let valuation <- world[9](m, w)
                let expected <- Values.value(valuation, a)
                let found <- value_at[9](denotation, w)
                return found == expected

    define denotations() : Bool !{} =
        let m <- nine()
        let xs <- formulas()
        formulas_agree(m, xs)

    define disjunction() : Partial[9] !{} =
        let x <- left()
        let y <- right()
        P.disjunct[9](x, y)

    define dual() : Partial[9] !{} =
        let x <- left()
        let y <- right()
        let not_x <- P.negate[9](x)
        let not_y <- P.negate[9](y)
        let neither <- P.conjunct[9](not_x, not_y)
        P.negate[9](neither)

    test "the lifted connectives agree with the algebra at every world" =
        expect connectives()

    test "denotations agree with the values of formulas at every world" =
        expect denotations()

    test "the lifted disjunction is the De Morgan dual of the lifted conjunction" =
        expect disjunction() == dual()

module StrongAgreement = Agreement(M.StrongKleene)
module WeakAgreement = Agreement(M.WeakKleene)

define round_trip(v : M.Kleene) : Bool !{} =
    let (d, t) <- encode(v)
    let back <- decode(d, t)
    return back == v && ((not t) || d)

property "every value has one encoding, with truth inside definedness" forall (v : M.Kleene) =
    expect round_trip(v)

# The encoding of the decoded pair keeps the definedness and clears truth
# outside it.
define normalized_round_trip(d : Bool, t : Bool) : Bool !{} =
    let v <- decode(d, t)
    let (d2, t2) <- encode(v)
    return d2 == d && t2 == (d && t) && ((not t2) || d2)

property "encoding a decoded pair normalizes it" forall (d : Bool, t : Bool) =
    expect normalized_round_trip(d, t)

# Whether two pairs have the same definedness and the same truth at every
# world.
define same_masks[n : Nat](x : Partial[n], y : Partial[n]) : Bool !{} =
    let (xd, xt) = x
    let (yd, yt) = y
    let differing = sum(for w : Fin n. select(xd[w] == yd[w] && xt[w] == yt[w], 0, 1))
    return differing == 0

define undefined_encodings_identified() : Bool !{} =
    let a <- normalize[1](([false], [true]))
    let b <- normalize[1](([false], [false]))
    let identified <- same_masks[1](a, b)
    let cleared <- same_masks[1](a, ([false], [false]))
    return identified && cleared

define truth_cleared_only_outside_definedness() : Bool !{} =
    let mixed <- normalize[2](([true, false], [true, true]))
    let true_world <- normalize[1](([true], [true]))
    let false_world <- normalize[1](([true], [false]))
    let cleared <- same_masks[2](mixed, ([true, false], [true, false]))
    let identified <- same_masks[1](true_world, false_world)
    return cleared && not identified

test "normalize identifies the two encodings of an undefined world" =
    expect undefined_encodings_identified()
    expect truth_cleared_only_outside_definedness()

```

## Strong and weak conditionals

The two algebras differ where an operand is undefined, and a conditional whose consequent is undefined exactly where its antecedent is false shows the difference. Take four worlds, an antecedent $p$ that is true at $w_0$ and $w_1$ and false at $w_2$ and $w_3$, and a consequent $q$ that is true at $w_0$, false at $w_1$, and undefined at $w_2$ and $w_3$.

Under the strong operations, a false antecedent makes $p \to q$ true whatever the value of $q$, so the conditional is defined at every world and false only at $w_1$. Under the weak operations, it is undefined wherever $q$ is. The first block below defines the two conditionals, and the second states the expected pairs of masks as a checked example.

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

## References

- Beaver, D., & Krahmer, E. (2001). A partial account of presupposition projection. *Journal of Logic, Language and Information*, 10(2), 147–182. [doi:10.1023/A:1008371413822](https://doi.org/10.1023/A:1008371413822)
