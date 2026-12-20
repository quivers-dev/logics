---
title: "Reduction and bounded normalization"
description: "Leftmost outermost reduction from the oriented equations of the syntax, normalization under a bound for any term, and normalization of terms known to terminate."
---

One step of reduction contracts a redex:

$$
(\lambda x.\, M)\, N \to M[N/x], \qquad \pi_1 \langle M, N \rangle \to M, \qquad \pi_2 \langle M, N \rangle \to N.
$$

These rules are the oriented equations of [`lambda_calculus.syntax`](syntax.qvr.md), and `step` is the
`Lambda.Term.step` the compiler generates from them, which contracts the leftmost outermost redex. On an untyped term,
repeated steps need not end: $\Omega = (\lambda x.\, x\, x)\, (\lambda x.\, x\, x)$ steps to itself. Two normalizers
guard against this.

- `reduce(n, M)` takes at most $n$ steps and says whether it reached a normal form. It folds over a budget of $n$
  steps, and stops stepping once the term is normal. Leftmost outermost reduction reaches the normal form of every
  term that has one, given enough steps.
- `Typing.normalize(Γ, M)` in [`lambda_calculus.typing`](typing.qvr.md) first infers a type for $M$ and refuses a
  term without one. It then calls `normal_form`, the generated `Lambda.Term.normalize`. Every typable term is strongly
  normalizing, so the steps it takes end. Strong normalization of the simply typed lambda calculus is the theorem of
  [Tait (1967)](https://doi.org/10.2307/2271658); his method of reducibility extends to products and the unit type,
  and it covers Curry terms, since a Curry typing with type variables is a typing with base types. Constants have no
  reduction rules here, so they do not affect it.

`normal_form` is therefore exported only for callers that have established termination, as `Typing.normalize` does.

```qvr
import std.data as D
import lambda_calculus.syntax as S
open S

#! The result of a bounded normalization: a normal form, or the term reached
#! when the steps ran out.
export family Normalization : Type
    constructor Reached : Lambda.Term -> Normalization
    constructor Unfinished : Lambda.Term -> Normalization

#! One leftmost outermost step, if `t` has a redex.
export define step(t : Lambda.Term) : D.Option[Lambda.Term] !{} =
    let r <- Lambda.Term.step(t)
    case r
        Lambda.Term.Step.some(u) =>
            return D.Some(u)
        Lambda.Term.Step.none =>
            return D.None

#! At most `fuel` leftmost outermost steps.
export define reduce(fuel : Int, t : Lambda.Term) : Normalization !{} =
    let budget <- D.range(0, fuel)
    let last <- D.fold_left[Int, Normalization](advance, Unfinished(t), budget)
    case last
        Reached(_) =>
            return last
        Unfinished(u) =>
            let more <- step(u)
            case more
                D.None =>
                    return Reached(u)
                D.Some(_) =>
                    return last
where
    define advance(state : Normalization, i : Int) : Normalization !{} =
        case state
            Reached(_) =>
                return state
            Unfinished(u) =>
                let more <- step(u)
                case more
                    D.None =>
                        return Reached(u)
                    D.Some(v) =>
                        return Unfinished(v)

#! The normal form of a term on which reduction terminates, such as a typable
#! term; on any other term it does not return.
export define normal_form(t : Lambda.Term) : Lambda.Term !{} =
    Lambda.Term.normalize(t)
```

## Tests

$\Omega$ has no normal form, so a bounded reduction stops at $\Omega$ itself. $(\lambda x.\, c)\, \Omega$ has a normal
form, which leftmost outermost reduction reaches, since it contracts the outer redex and discards $\Omega$. The term
$\pi_1 \langle K\, y\, x, \star \rangle$, with $K = \lambda x.\, \lambda y.\, x$, needs more than one step to reach $y$.
The property checks that a reduction reported as reaching a term has reached a normal form.

```qvr
define omega() : Lambda.Term !{} =
    let w = Lam(Omitted, App(Lambda.Term.var(0), Lambda.Term.var(0)))
    return App(w, w)

define omega_unfinished() : Bool !{} =
    let o <- omega()
    let bounded <- reduce(50, o)
    case bounded
        Unfinished(t) =>
            Lambda.Term.eq(t, o)
        Reached(_) =>
            return false

define discarded() : Bool !{} =
    let o <- omega()
    let bounded <- reduce(5, App(Lam(Omitted, Const("c")), o))
    case bounded
        Reached(Const("c")) =>
            return true
        _ =>
            return false

define projections() : Bool !{} =
    let k = Lam(Omitted, Lam(Omitted, Lambda.Term.var(1)))
    let t = Fst(Pair(App(App(k, Lambda.Term.var(1)), Lambda.Term.var(0)), Star))
    let bounded <- reduce(10, t)
    let short <- reduce(1, t)
    let none <- reduce(0, Lambda.Term.var(1))
    case (bounded, short, none)
        (Reached(u), Unfinished(_), Reached(_)) =>
            Lambda.Term.eq(u, Lambda.Term.var(1))
        _ =>
            return false

define reached_is_normal(t : Lambda.Term) : Bool !{} =
    let r <- reduce(8, t)
    case r
        Reached(u) =>
            let more <- step(u)
            let can_step <- D.is_some[Lambda.Term](more)
            return not can_step
        Unfinished(_) =>
            return true

property "a reduction that reaches a term reaches a normal form" [cases=300, seed=1, size=6] forall (t : Lambda.Term) =
    expect reached_is_normal(t)

test "a term with no normal form is unfinished under a bound" =
    expect omega_unfinished()
    expect discarded()

test "bounded reduction reaches the normal form of a projection" =
    expect projections()
```
