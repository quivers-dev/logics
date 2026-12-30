---
title: "Set models of the typed lambda calculus"
description: "Finite set models that interpret types by the sizes of sets, with satisfaction of a typing judgment and no value for a type the model does not size."
---

Reading types as finite sets gives a test of which judgments can hold. A set model gives each base type and each type variable a finite set, of which only the size matters. It interprets $A \to B$ as the set of functions from $A$ to $B$, $A \times B$ as the set of pairs, and $\mathbf{1}$ as a one-element set:

$$
|A \to B| = |B|^{|A|}, \qquad |A \times B| = |A|\,|B|, \qquad |\mathbf{1}| = 1.
$$

`Sized(bases, variables)` lists the sizes of the base types and of the type variables, in that order. A type that contains a base type or a type variable that the model does not list has no value in it, and `cardinality` returns `None` for such a type. A negative listed size names no set, and the module treats it as unlisted.

$\Gamma \vdash A$ is satisfied in a model when there is a function from the product of the premises to $A$, that is, when some premise is empty or $A$ is not. `satisfied` returns `L.Satisfied` or `L.Unsatisfied` by that criterion, and `L.NoValue` when the conclusion or any premise has no value.

Every provable judgment is satisfied in every set model that gives its types a value. The converse fails: Peirce's law $((a \to b) \to a) \to a$ is satisfied in every such model and has no proof. The tests of [`lambda_calculus`](../lambda_calculus.qvr.md) check both statements on its sample judgments and three models.

`cardinality` is the derived fold of the type, and it computes a power as a product of copies of the base, so that $0^0 = 1$. `satisfied` reads the premises with the standard library's `map`, `find`, and `any`.

```qvr
import std.data as D
import logic as L
import lambda_calculus.syntax as S
open S

#! The sizes of base types and of type variables.
export family Sizes : Type
    constructor Sized : D.List[String * Int], D.List[String * Int] -> Sizes

# A listed size, or none when the name is unlisted or its size is negative.
define size_of(entries : D.List[String * Int], name : String) : D.Option[Int] !{} =
    let found <- D.lookup[String, Int](D.eq_string, name, entries)
    case found
        D.Some(n) =>
            if n >= 0 then
                return found
            else
                return D.None
        D.None =>
            return D.None

define power(b : Int, e : Int) : Int !{} =
    let factors <- D.replicate[Int](e, b)
    D.fold_left[Int, Int](D.mul_int, 1, factors)

#! The size of the set a type denotes, if the model gives one.
export define cardinality(m : Sizes, t : Lambda.Type) : D.Option[Int] !{} =
    Lambda.Type.fold[D.Option[Int]](base, variable, arrow, product, unit_type, t)
where
    define base(name : String) : D.Option[Int] !{} =
        let Sized(bases, _) = m
        size_of(bases, name)
    define variable(name : String) : D.Option[Int] !{} =
        let Sized(_, variables) = m
        size_of(variables, name)
    define arrow(x : D.Option[Int], y : D.Option[Int]) : D.Option[Int] !{} =
        case (x, y)
            (D.Some(i), D.Some(j)) =>
                let k <- power(j, i)
                return D.Some(k)
            _ =>
                return D.None
    define product(x : D.Option[Int], y : D.Option[Int]) : D.Option[Int] !{} =
        case (x, y)
            (D.Some(i), D.Some(j)) =>
                return D.Some(i * j)
            _ =>
                return D.None
    define unit_type() : D.Option[Int] !{} =
        return D.Some(1)

#! Satisfaction of a judgment in a set model.
export define satisfied(m : Sizes, premises : D.List[Lambda.Type], conclusion : Lambda.Type) : L.Status !{} =
    let c <- cardinality(m, conclusion)
    case c
        D.None =>
            return L.NoValue
        D.Some(n) =>
            let sizes <- D.List.map[Lambda.Type, D.Option[Int]](size, premises)
            let missing <- D.find[D.Option[Int]](unsized, sizes)
            let empty <- D.any[D.Option[Int]](is_empty, sizes)
            case missing
                D.Some(_) =>
                    return L.NoValue
                D.None =>
                    if empty || n > 0 then
                        return L.Satisfied
                    else
                        return L.Unsatisfied
where
    define size(a : Lambda.Type) : D.Option[Int] !{} =
        cardinality(m, a)
    define unsized(k : D.Option[Int]) : Bool !{} =
        case k
            D.None =>
                return true
            D.Some(_) =>
                return false
    define is_empty(k : D.Option[Int]) : Bool !{} =
        case k
            D.Some(0) =>
                return true
            _ =>
                return false
```

## Tests

The tests use a model in which $a$ has two elements, $b$ three, and $z$ none. In it $a \to b$ has nine elements and $a \times \mathbf{1}$ two, and $c \to a$ has no value, since the model does not list $c$. The judgment $z \vdash z$ is satisfied because its premise is empty, $a \vdash z$ is unsatisfied, and $c \vdash a$ has no value. A last test lists a base type $n$ with size $-1$ and a type variable with size $-3$. Neither has a cardinality, nor does $a \to n$, and the judgment $n \vdash a$ has no value.

```qvr
define two_three() : Sizes !{} =
    return Sized(D.Cons(("a", 2), D.Cons(("b", 3), D.Cons(("z", 0), D.Nil))), D.Nil)

define sizes() : Bool !{} =
    let m <- two_three()
    let arrow <- cardinality(m, Arrow(Base("a"), Base("b")))
    let pair <- cardinality(m, Product(Base("a"), Unit))
    let unknown <- cardinality(m, Arrow(Base("c"), Base("a")))
    case (arrow, pair, unknown)
        (D.Some(9), D.Some(2), D.None) =>
            return true
        _ =>
            return false

define satisfaction() : Bool !{} =
    let m <- two_three()
    let vacuous <- satisfied(m, D.Cons(Base("z"), D.Nil), Base("z"))
    let fails <- satisfied(m, D.Cons(Base("a"), D.Nil), Base("z"))
    let unvalued <- satisfied(m, D.Cons(Base("c"), D.Nil), Base("a"))
    case (vacuous, fails, unvalued)
        (L.Satisfied, L.Unsatisfied, L.NoValue) =>
            return true
        _ =>
            return false

# A negative size names no set: a type built from it has no value, and so
# has a judgment that uses it.
define negative_size() : Bool !{} =
    let m = Sized(D.Cons(("a", 2), D.Cons(("n", -1), D.Nil)), D.Cons(("v", -3), D.Nil))
    let base <- cardinality(m, Base("n"))
    let variable <- cardinality(m, Var("v"))
    let arrow <- cardinality(m, Arrow(Base("a"), Base("n")))
    let judged <- satisfied(m, D.Cons(Base("n"), D.Nil), Base("a"))
    case (base, variable, arrow)
        (D.None, D.None, D.None) =>
            return judged == L.NoValue
        _ =>
            return false

test "a negative size gives no value" =
    expect negative_size()

test "a set model sizes types by exponent and product" =
    expect sizes()

test "an empty premise satisfies and an unsized premise has no value" =
    expect satisfaction()
```
