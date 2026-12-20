---
title: Checking quantified proofs
description: Check universal and existential rules, equality substitution, and the scope of a witness.
---

Universal elimination may substitute an in-scope term. Existential elimination has a different condition. It introduces a fresh parameter and checks that the conclusion is independent of it.

```qvr
import classical_logic.first_order as L
open L (FirstOrder, Predicate, Function, NoArguments, Argument, Forall, Exists, Equal, Implies, Truth, Negate, Disjoin, Falsity)
import classical_logic.first_order.proofs as P
open P
import std.data as D

define pred(t : FirstOrder.Term) : FirstOrder.Formula !{} =
    return Predicate("p", Argument(t, NoArguments))

define one(a : FirstOrder.Formula) : D.List[FirstOrder.Formula] !{} =
    return D.Cons(a, D.Nil)

define two(a : FirstOrder.Formula, b : FirstOrder.Formula) : D.List[FirstOrder.Formula] !{} =
    return D.Cons(a, D.Cons(b, D.Nil))

test "generalization retains a previously free parameter" =
    let x = FirstOrder.Term.var(0)
    let y = FirstOrder.Term.var(1)
    let old = pred(x)
    let raised = pred(y)
    let hypotheses = one(old)
    expect P.check(hypotheses, Generalize(Hypothesis(0)), Forall(raised), 1)
    expect not P.check(hypotheses, Generalize(Hypothesis(0)), Forall(old), 1)
    expect not P.check(hypotheses, Hypothesis(0), old, 0)

test "witnesses must be in scope and cannot escape an elimination" =
    let x = FirstOrder.Term.var(0)
    let a = Function("a", NoArguments)
    let body = pred(x)
    let grounded = pred(a)
    expect P.check(D.Cons(Forall(body), D.Nil), Specialize(Hypothesis(0), a), grounded, 0)
    expect not P.check(D.Cons(Forall(body), D.Nil), Specialize(Hypothesis(0), x), body, 0)
    expect P.check(D.Cons(grounded, D.Nil), Pack(body, a, Hypothesis(0)), Exists(body), 0)
    expect P.check(D.Cons(Exists(body), D.Nil), Unpack(Hypothesis(0), TruthIntro), Truth, 0)
    expect P.infer(D.Cons(Exists(body), D.Nil), Unpack(Hypothesis(0), Hypothesis(0)), 0) == D.None

test "equality replacement checks both the equality and the instantiated formula" =
    let x = FirstOrder.Term.var(0)
    let a = Function("a", NoArguments)
    let b = Function("b", NoArguments)
    let body = pred(x)
    let pa = pred(a)
    let pb = pred(b)
    let context = two(Equal(a, b), pa)
    expect P.check(context, Replace(body, Hypothesis(0), Hypothesis(1)), pb, 0)
    expect not P.check(context, Replace(body, Reflexivity(b), Hypothesis(1)), pb, 0)
    expect not P.check(context, Replace(body, Hypothesis(1), Hypothesis(1)), pb, 0)

test "equality replacement lifts a parameter past an inner quantifier" =
    let x = FirstOrder.Term.var(0)
    let raised = FirstOrder.Term.var(1)
    let a = Function("a", NoArguments)
    let body = Forall(Predicate("r", Argument(x, Argument(raised, NoArguments))))
    let before = Forall(Predicate("r", Argument(x, Argument(a, NoArguments))))
    let after = body
    let captured = Forall(Predicate("r", Argument(x, Argument(x, NoArguments))))
    let context = two(Equal(a, x), before)
    let proof = Replace(body, Hypothesis(0), Hypothesis(1))
    expect P.check(context, proof, after, 1)
    expect not P.check(context, proof, captured, 1)

test "reductio proves excluded middle for a quantified formula" =
    let atom = pred(FirstOrder.Term.var(0))
    let proposition = Forall(atom)
    let alternative = Disjoin(proposition, Negate(proposition))
    let left = LeftDisjunct(Hypothesis(0), Negate(proposition))
    let not_a = Negation(proposition, Contradiction(Hypothesis(1), left))
    let right = RightDisjunct(proposition, not_a)
    expect P.ClosedProofs.check(D.Nil, Reductio(alternative, Contradiction(Hypothesis(0), right)), alternative)
    expect not P.ClosedProofs.check(D.Nil, Explosion(proposition, TruthIntro), proposition)
```
