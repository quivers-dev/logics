---
title: Checking classical first-order proofs
description: Infer conclusions of first-order natural deductions with equality and checked eigenvariable conditions.
---

A proof checker must determine which formula, if any, a given first-order derivation establishes from a given list of assumptions. A `Derivation` is a natural deduction in the sense of [Gentzen (1935)](https://doi.org/10.1007/BF01201353) over the formulas of [`classical_logic.first_order`](../first_order.qvr.md): it is either a reference to an assumption or a constructor that records the last rule applied and the derivations of its premises. This module infers the conclusion of a derivation, and it returns nothing when some step is not an instance of its rule.

A derivation is checked relative to two scopes, which are counted separately. The assumptions form a list, and `Hypothesis(i)` refers to entry $i$ counting from zero at the head. A rule that discharges an assumption adds it at the head, so the indices of the earlier assumptions increase by one inside its subderivation. The term scope is a number `depth` of free term parameters, and a formula is in scope when each of its free de Bruijn indices is below `depth` after discounting the quantifiers above it.

## Proof rules

The propositional rules are the introduction and elimination rules for conjunction, disjunction, implication and negation, with `TruthIntro` and `Explosion` for the two constants. The two branches of `Cases` each add the corresponding disjunct to the assumptions and must derive the same formula. `Negation` derives $\neg A$ from a derivation of falsity under the assumption $A$, and `Contradiction` derives falsity from derivations of $\neg A$ and $A$. `Reductio` is the classical rule: it derives $A$ from a derivation of falsity under the assumption $\neg A$. Wherever a constructor supplies a formula or a term that its subderivations do not determine, the checker requires it to be in scope.

The quantifier rules carry the eigenvariable conditions. `Generalize` checks its subderivation with one fresh term parameter, which has index 0, after shifting the free indices of every assumption by one. No assumption can thus mention the parameter, which the inferred conclusion binds with `Forall`. `Specialize` instantiates the body of a derived universal formula with a witness term in scope, and `Pack(body, witness, child)` derives `Exists(body)` from a derivation of the instance of `body` at the witness. `Unpack` checks its second subderivation with a fresh parameter and with the body of the derived existential formula as an added assumption. Its result may leave that scope only if the parameter does not occur in it, and the remaining indices are then lowered by one.

The equality rules are `Reflexivity(t)`, which derives $t = t$ for a term in scope, and `Replace(body, equality, child)`, which takes derivations of $s = t$ and $A[s/x]$ and concludes $A[t/x]$. Here `body` is $A$ as a formula under one additional term binder for $x$. Both instances are computed by the substitution that Quivers generates for the first-order syntax, which lifts the substituted term under the quantifiers of $A$ and so avoids capture.

The fence below defines `Derivation`, its alias `Proof` and the unexported function `derive`, which computes the conclusion of a derivation as a `D.Option[Formula]`. Unlike `Derives` in [`classical_logic.propositional`](../propositional.qvr.md#natural-deduction), `derive` is a function and not a judgment, for two reasons: (i) the entry points of this module are QVR computations, and a judgment can be called only from the host; and (ii) the context of a judgment cannot bind a term variable inside a proof, which the eigenvariable of `Generalize` and `Unpack` requires. Unlike `Derives` in [`classical_logic.propositional`](../propositional.qvr.md#natural-deduction), `derive` is a function and not a judgment, for two reasons: (i) the entry points of this module are QVR computations, and a judgment can be called only from the host; and (ii) the context of a judgment cannot bind a term variable inside a proof, which the eigenvariable of `Generalize` and `Unpack` requires.

```qvr
import classical_logic.first_order as L
open L (FirstOrder, Truth, Falsity, Negate, Conjoin, Disjoin, Implies, Forall, Exists, Equal, Function, Predicate, Argument, NoArguments)
import logic.judgments as J
import std.data as D

family Formula : Type = FirstOrder.Formula
family Context : Type = D.List[Formula]

export family Derivation : Type
    constructor Hypothesis : Int -> Derivation
    constructor TruthIntro : Derivation
    constructor Explosion : Formula * Derivation -> Derivation
    constructor Conjunction : Derivation * Derivation -> Derivation
    constructor LeftConjunct : Derivation -> Derivation
    constructor RightConjunct : Derivation -> Derivation
    constructor LeftDisjunct : Derivation * Formula -> Derivation
    constructor RightDisjunct : Formula * Derivation -> Derivation
    constructor Cases : Derivation * Derivation * Derivation -> Derivation
    constructor Implication : Formula * Derivation -> Derivation
    constructor Apply : Derivation * Derivation -> Derivation
    constructor Negation : Formula * Derivation -> Derivation
    constructor Contradiction : Derivation * Derivation -> Derivation
    constructor Reductio : Formula * Derivation -> Derivation
    constructor Generalize : Derivation -> Derivation
    constructor Specialize : Derivation * FirstOrder.Term -> Derivation
    constructor Pack : Formula * FirstOrder.Term * Derivation -> Derivation
    constructor Unpack : Derivation * Derivation -> Derivation
    constructor Reflexivity : FirstOrder.Term -> Derivation
    constructor Replace : Formula * Derivation * Derivation -> Derivation

export family Proof : Type = Derivation

define term_scoped(t : FirstOrder.Term, depth : Int) : Bool !{} =
    case t
        FirstOrder.Term.var(i) =>
            return i >= 0 && i < depth
        Function(_, terms) =>
            arguments_scoped(terms, depth)

define arguments_scoped(terms : FirstOrder.Arguments, depth : Int) : Bool !{} =
    case terms
        NoArguments =>
            return true
        Argument(t, rest) =>
            let first <- term_scoped(t, depth)
            let tail <- arguments_scoped(rest, depth)
            return first && tail

# A formula as the check, at a binding depth, that its variables are bound.
family Scope : Type = Int -> Bool !{}

define scoped(f : Formula, depth : Int) : Bool !{} =
    let check <- FirstOrder.Formula.fold[Scope](predicate, equal, constant, constant, same, both, both, both, binder, binder, f)
    check(depth)
where
    define constant() : Scope !{} =
        return at
    where
        define at(d : Int) : Bool !{} =
            return true
    define predicate(name : String, terms : FirstOrder.Arguments) : Scope !{} =
        return at
    where
        define at(d : Int) : Bool !{} =
            arguments_scoped(terms, d)
    define equal(a : FirstOrder.Term, b : FirstOrder.Term) : Scope !{} =
        return at
    where
        define at(d : Int) : Bool !{} =
            let left <- term_scoped(a, d)
            let right <- term_scoped(b, d)
            return left && right
    define same(x : Scope) : Scope !{} =
        return x
    define both(x : Scope, y : Scope) : Scope !{} =
        return at
    where
        define at(d : Int) : Bool !{} =
            let left <- x(d)
            let right <- y(d)
            return left && right
    define binder(body : Scope) : Scope !{} =
        return at
    where
        define at(d : Int) : Bool !{} =
            body(d + 1)

define weaken(context : Context) : Context !{} =
    D.List.map[Formula, Formula](lifted, context)
where
    define lifted(a : Formula) : Formula !{} =
        FirstOrder.Formula.shift(a, 0, 1)

define same_result(found : D.Option[Formula], expected : Formula) : Bool !{} =
    case found
        D.Some(a) =>
            FirstOrder.Formula.eq(a, expected)
        D.None =>
            return false

define derive(context : Context, proof : Proof, depth : Int) : D.Option[Formula] !{} =
    case proof
        Hypothesis(i) =>
            if i < 0 then
                return D.None
            else
                D.nth[Formula](context, i)
        TruthIntro =>
            return D.Some(Truth)
        Explosion(a, child) =>
            from_false(context, child, a)
        Conjunction(left, right) =>
            let x <- derive(context, left, depth)
            let y <- derive(context, right, depth)
            case (x, y)
                (D.Some(a), D.Some(b)) =>
                    return D.Some(Conjoin(a, b))
                _ =>
                    return D.None
        LeftConjunct(child) =>
            let found <- derive(context, child, depth)
            case found
                D.Some(Conjoin(a, _)) =>
                    return D.Some(a)
                _ =>
                    return D.None
        RightConjunct(child) =>
            let found <- derive(context, child, depth)
            case found
                D.Some(Conjoin(_, b)) =>
                    return D.Some(b)
                _ =>
                    return D.None
        LeftDisjunct(child, b) =>
            let ok <- scoped(b, depth)
            let found <- derive(context, child, depth)
            case (ok, found)
                (true, D.Some(a)) =>
                    return D.Some(Disjoin(a, b))
                _ =>
                    return D.None
        RightDisjunct(a, child) =>
            let ok <- scoped(a, depth)
            let found <- derive(context, child, depth)
            case (ok, found)
                (true, D.Some(b)) =>
                    return D.Some(Disjoin(a, b))
                _ =>
                    return D.None
        Cases(choice, left, right) =>
            let found <- derive(context, choice, depth)
            case found
                D.Some(Disjoin(a, b)) =>
                    let left_goal <- derive(D.Cons(a, context), left, depth)
                    let right_goal <- derive(D.Cons(b, context), right, depth)
                    case left_goal
                        D.Some(goal) =>
                            let same <- same_result(right_goal, goal)
                            if same then
                                return left_goal
                            else
                                return D.None
                        D.None =>
                            return D.None
                _ =>
                    return D.None
        Implication(a, child) =>
            let ok <- scoped(a, depth)
            if ok then
                let found <- derive(D.Cons(a, context), child, depth)
                case found
                    D.Some(b) =>
                        return D.Some(Implies(a, b))
                    D.None =>
                        return D.None
            else
                return D.None
        Apply(operator, argument) =>
            let found <- derive(context, operator, depth)
            case found
                D.Some(Implies(a, b)) =>
                    require(context, argument, a, b)
                _ =>
                    return D.None
        Negation(a, child) =>
            from_false(D.Cons(a, context), child, Negate(a))
        Contradiction(negative, positive) =>
            let found <- derive(context, negative, depth)
            case found
                D.Some(Negate(a)) =>
                    require(context, positive, a, Falsity)
                _ =>
                    return D.None
        Reductio(a, child) =>
            from_false(D.Cons(Negate(a), context), child, a)
        Generalize(child) =>
            let raised <- weaken(context)
            let found <- derive(raised, child, depth + 1)
            case found
                D.Some(body) =>
                    return D.Some(Forall(body))
                D.None =>
                    return D.None
        Specialize(child, witness) =>
            let ok <- term_scoped(witness, depth)
            let found <- derive(context, child, depth)
            case (ok, found)
                (true, D.Some(Forall(body))) =>
                    let opened <- FirstOrder.Formula.instantiate.Term(body, witness)
                    return D.Some(opened)
                _ =>
                    return D.None
        Pack(body, witness, child) =>
            let ok <- term_scoped(witness, depth)
            let body_ok <- scoped(body, depth + 1)
            if ok && body_ok then
                let opened <- FirstOrder.Formula.instantiate.Term(body, witness)
                require(context, child, opened, Exists(body))
            else
                return D.None
        Unpack(existential, child) =>
            let found <- derive(context, existential, depth)
            case found
                D.Some(Exists(body)) =>
                    let raised <- weaken(context)
                    let result <- derive(D.Cons(body, raised), child, depth + 1)
                    case result
                        D.Some(goal) =>
                            let escapes <- FirstOrder.Formula.occurs(goal, 0)
                            if escapes then
                                return D.None
                            else
                                let lowered <- FirstOrder.Formula.shift(goal, 1, -1)
                                return D.Some(lowered)
                        D.None =>
                            return D.None
                _ =>
                    return D.None
        Reflexivity(t) =>
            let ok <- term_scoped(t, depth)
            if ok then
                return D.Some(Equal(t, t))
            else
                return D.None
        Replace(body, equality, child) =>
            let valid <- scoped(body, depth + 1)
            let found <- derive(context, equality, depth)
            case (valid, found)
                (true, D.Some(Equal(left, right))) =>
                    let before <- FirstOrder.Formula.instantiate.Term(body, left)
                    let after <- FirstOrder.Formula.instantiate.Term(body, right)
                    require(context, child, before, after)
                _ =>
                    return D.None
where
    define require(assumptions : Context, child : Proof, needed : Formula, result : Formula) : D.Option[Formula] !{} =
        let found <- derive(assumptions, child, depth)
        let ok <- same_result(found, needed)
        if ok then
            return D.Some(result)
        else
            return D.None

    define from_false(assumptions : Context, child : Proof, result : Formula) : D.Option[Formula] !{} =
        let ok <- scoped(result, depth)
        if ok then
            require(assumptions, child, Falsity, result)
        else
            return D.None
```

## Checking a conclusion

The fence below gives the three exported entry points, all with the empty effect row. `infer(assumptions, proof, parameters)` returns `Some` of the inferred conclusion. It returns `None` when `parameters` is negative, when an assumption is out of scope for that number of parameters, or when some step of the proof is not an instance of its rule. `check(assumptions, proof, goal, parameters)` is true exactly when `infer` succeeds with a formula syntactically equal to `goal`. Since bound variables are indices, syntactic equality identifies formulas that differ only in the names of their bound variables.

The module `ClosedProofs` implements the [proof signature](https://github.com/quivers-dev/logics/blob/23fa62b426046d4a0fefb150a1d25ff2b2b5e632/packages/logic/src/logic/judgments.qvr.md) `logic.judgments.Proofs` for judgments without free term parameters, that is with `parameters` fixed at zero.

Checking is by computation, and the type checker establishes only that the entry points have the stated types. The package does not prove that the rules are sound for evaluation in finite structures, and no test compares the two. The [worked example](../examples/quantified_proofs.qvr.md) tests the scope conditions and the equality rules on accepted and rejected derivations.

```qvr
export define infer(assumptions : Context, proof : Proof, parameters : Int) : D.Option[Formula] !{} =
    let context_ok <- D.all[Formula](valid, assumptions)
    if parameters >= 0 && context_ok then
        derive(assumptions, proof, parameters)
    else
        return D.None
where
    define valid(a : Formula) : Bool !{} =
        scoped(a, parameters)

export define check(assumptions : Context, proof : Proof, goal : Formula, parameters : Int) : Bool !{} =
    let found <- infer(assumptions, proof, parameters)
    same_result(found, goal)

export module ClosedProofs : J.Proofs
    export family Formula : Type = FirstOrder.Formula
    export family Context : Type = D.List[Formula]
    export family Proof : Type = Derivation

    export define same_formula(a : Formula, b : Formula) : Bool !{} =
        FirstOrder.Formula.eq(a, b)

    export define check(assumptions : Context, proof : Proof, goal : Formula) : Bool !{} =
        let found <- infer(assumptions, proof, 0)
        same_result(found, goal)
```

## References

- Gentzen, G. (1935). Untersuchungen über das logische Schließen. I. *Mathematische Zeitschrift*, 39(1), 176–210. [doi:10.1007/BF01201353](https://doi.org/10.1007/BF01201353)
