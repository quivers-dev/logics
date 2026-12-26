---
title: Checking quantified proofs
description: Check universal and existential rules, equality substitution, and the scope of a witness.
---

The checker of [`classical_logic.first_order.proofs`](../first_order/proofs.qvr.md) accepts a step at a quantifier or an equality only under side conditions, and the conditions differ by rule. Universal elimination may substitute any term in scope. Universal introduction and existential elimination each introduce a fresh parameter, and existential elimination requires in addition that its conclusion not mention that parameter. Equality replacement requires a derivation of the equation and a derivation of the instance at its left-hand side.

The fence below has five tests over a unary predicate `p`, a binary predicate `r` and the constants `a` and `b`. Each pairs an accepted derivation with at least one rejected variant, so a checker that accepted every derivation would fail all five. Derivations are written as quotations with named binders.

1. Under the assumption $p(c)$ for a free parameter $c$, `Generalize` derives $\forall x\, p(c)$, in which the index of $c$ has been raised past the new binder, and it does not derive $\forall x\, p(x)$. The same assumption is out of scope when the judgment has no parameters.
2. From $\forall x\, p(x)$, `Specialize` derives $p(a)$ but rejects a variable that is not in scope as its witness. `Pack` derives $\exists x\, p(x)$ from $p(a)$. `Unpack` derives `Truth` from $\exists x\, p(x)$, but it rejects a subderivation that returns the body $p(c)$ itself, whose conclusion mentions the fresh parameter.
3. From $a = b$ and $p(a)$, `Replace` derives $p(b)$. It is rejected when the equation supplied is $b = b$, and when the first subderivation does not derive an equation at all.
4. With one parameter $c$, from $a = c$ and $\forall y\, r(y, a)$, `Replace` derives $\forall y\, r(y, c)$. The index of $c$ is raised under the quantifier, and the captured formula $\forall y\, r(y, y)$ is rejected.
5. `Reductio` derives $(\forall x\, p(x)) \lor \neg \forall x\, p(x)$ from no assumptions through `ClosedProofs.check`, which rejects an `Explosion` whose subderivation derives `Truth`.

```qvr
import classical_logic.first_order as L
import classical_logic.first_order.proofs as P
import std.data as D
open L (FirstOrder, Predicate, Function, NoArguments, Argument, Forall, Exists, Equal, Implies, Truth, Negate, Disjoin, Falsity, Hypothesis, TruthIntro, Explosion, LeftDisjunct, RightDisjunct, Negation, Contradiction, Reductio, Generalize, Specialize, Pack, Unpack, Reflexivity, Replace)
open P
open notation L.FirstOrderNotation

define pred(t : FirstOrder.Term) : FirstOrder.Formula !{} =
    return Predicate("p", Argument(t, NoArguments))

define one(a : FirstOrder.Formula) : D.List[FirstOrder.Formula] !{} =
    return D.Cons(a, D.Nil)

define two(a : FirstOrder.Formula, b : FirstOrder.Formula) : D.List[FirstOrder.Formula] !{} =
    return D.Cons(a, D.Cons(b, D.Nil))

define generalized() : FirstOrder.Derivation !{} =
    return [| Generalize(x. Hypothesis(0)) |]

test "generalization retains a previously free parameter" =
    let x = FirstOrder.Term.var(0)
    let y = FirstOrder.Term.var(1)
    let old = pred(x)
    let raised = pred(y)
    let hypotheses = one(old)
    expect P.check(hypotheses, generalized(), Forall(raised), 1)
    expect not P.check(hypotheses, generalized(), Forall(old), 1)
    expect not P.check(hypotheses, Hypothesis(0), old, 0)

define packed(a : FirstOrder.Term) : FirstOrder.Derivation !{} =
    return [| Pack(x. Predicate("p", Argument(x, NoArguments)), $a, Hypothesis(0)) |]

define unpacked_truth() : FirstOrder.Derivation !{} =
    return [| Unpack(Hypothesis(0), x h. TruthIntro) |]

define unpacked_body() : FirstOrder.Derivation !{} =
    return [| Unpack(Hypothesis(0), x h. h) |]

test "witnesses must be in scope and cannot escape an elimination" =
    let x = FirstOrder.Term.var(0)
    let a = Function("a", NoArguments)
    let body = pred(x)
    let grounded = pred(a)
    expect P.check(D.Cons(Forall(body), D.Nil), Specialize(Hypothesis(0), a), grounded, 0)
    expect not P.check(D.Cons(Forall(body), D.Nil), Specialize(Hypothesis(0), x), body, 0)
    expect P.check(D.Cons(grounded, D.Nil), packed(a), Exists(body), 0)
    expect P.check(D.Cons(Exists(body), D.Nil), unpacked_truth(), Truth, 0)
    expect P.infer(D.Cons(Exists(body), D.Nil), unpacked_body(), 0) == D.None

define reflexive(t : FirstOrder.Term) : FirstOrder.Derivation !{} =
    return [| Reflexivity($t) |]

define replaced(equation : FirstOrder.Derivation) : FirstOrder.Derivation !{} =
    return [| Replace(x. Predicate("p", Argument(x, NoArguments)), $equation, Hypothesis(1)) |]

test "equality replacement checks both the equality and the instantiated formula" =
    let a = Function("a", NoArguments)
    let b = Function("b", NoArguments)
    let pa = pred(a)
    let pb = pred(b)
    let context = two(Equal(a, b), pa)
    expect P.check(context, replaced(Hypothesis(0)), pb, 0)
    expect not P.check(context, replaced(reflexive(b)), pb, 0)
    expect not P.check(context, replaced(Hypothesis(1)), pb, 0)

define lifted() : FirstOrder.Derivation !{} =
    return [| Replace(x. ∀y. Predicate("r", Argument(y, Argument(x, NoArguments))), Hypothesis(0), Hypothesis(1)) |]

test "equality replacement lifts a parameter past an inner quantifier" =
    let x = FirstOrder.Term.var(0)
    let raised = FirstOrder.Term.var(1)
    let a = Function("a", NoArguments)
    let before = Forall(Predicate("r", Argument(x, Argument(a, NoArguments))))
    let after = Forall(Predicate("r", Argument(x, Argument(raised, NoArguments))))
    let captured = Forall(Predicate("r", Argument(x, Argument(x, NoArguments))))
    let context = two(Equal(a, x), before)
    expect P.check(context, lifted(), after, 1)
    expect not P.check(context, lifted(), captured, 1)

define excluded_middle(prop : FirstOrder.Formula) : FirstOrder.Derivation !{} =
    let alternative = Disjoin(prop, Negate(prop))
    return [| Reductio($alternative, h. Contradiction(h, RightDisjunct($prop, Negation($prop, g. Contradiction(h, LeftDisjunct(g, ¬$prop)))))) |]

define exploded(prop : FirstOrder.Formula) : FirstOrder.Derivation !{} =
    return [| Explosion($prop, TruthIntro) |]

test "reductio proves excluded middle for a quantified formula" =
    let atom = pred(FirstOrder.Term.var(0))
    let proposition = Forall(atom)
    let alternative = Disjoin(proposition, Negate(proposition))
    expect P.ClosedProofs.check(D.Nil, excluded_middle(proposition), alternative)
    expect not P.ClosedProofs.check(D.Nil, exploded(proposition), proposition)
```
