---
title: Checking classical first-order proofs
description: Infer conclusions of first-order natural deductions with equality and checked eigenvariable conditions.
---

A proof checker must determine which formula, if any, a given first-order derivation establishes from a given list of assumptions. A derivation is a term of the sort `Derivation` of the syntax `Proofs`, which extends `FirstOrder` in [`classical_logic.first_order`](../first_order.qvr.md). It represents a natural deduction in the sense of [Gentzen (1935, Section II)](https://doi.org/10.1007/BF01201353): each constructor records the last rule applied and the derivations of its premises. The rule set differs from his in two respects. He obtains the classical calculus by admitting the formulas $A \vee \neg A$ as initial formulas and gives no rules for equality, where this module uses the rule `Reductio` and adds `Reflexivity` and `Replace`. This module states the calculus as a deduction that infers the conclusion of a derivation, and a derivation with a step that is not an instance of its rule has no conclusion.

A derivation refers to an assumption in one of two ways. `Hypothesis(i)` is entry $i$ of the assumption list given to `infer`, counting from zero at the head. An assumption that a rule discharges is bound by that rule: in `Implication(A, h. P)` the variable `h` stands for the assumption $A$ inside `P`. Term parameters are free term variables, and a derivation is checked with a number of them, `parameters`. The index of a term variable counts only the binders of term variables, and the index of an assumption counts only the binders of assumptions. The tests and the [worked example](../examples/quantified_proofs.qvr.md) write derivations as quotations with named binders, for instance `[| Generalize(x. Implication(Predicate("p", Argument(x, NoArguments)), h. h)) |]`.

## Proof rules

The propositional rules are the introduction and elimination rules for conjunction, disjunction, implication, and negation, with `TruthIntro` and `Explosion` for the two constants. The two branches of `Cases(S, h. P, h. Q)` each bind the corresponding disjunct and must derive the same formula. `Negation(A, h. P)` derives $\neg A$ from a derivation of falsity under the assumption $A$, and `Contradiction` derives falsity from derivations of $\neg A$ and $A$. `Reductio(A, h. P)` is the classical rule: it derives $A$ from a derivation of falsity under the assumption $\neg A$.

The deduction `ND` is indexed by a world, which is the number of parameters in scope: the item `infer(N, P)` asks for the conclusion of `P` with the parameters `var(0)`, ..., `var(N - 1)`, and `has(N, P, A)` records that `P` proves $A$. A rule opens the scope of a binder by substitution. A discharged assumption is opened as `Opened(A)`, the deduction's name for an open hypothesis, which `infer` does not accept in its input. `Generalize(x. P)` opens `P` at the fresh parameter `var(N)` and moves to world `N + 1`; its conclusion abstracts that parameter, so `Forall` binds it. A formula or a term that a derivation provides is scoped by a rule variable, `[A : FirstOrder.Formula[N]]` or `[T : FirstOrder.Term[N]]`, so no item at world `N` mentions a variable at or above `N`, and `var(N)` is fresh.

`Specialize(P, T)` instantiates the body of a derived universal formula at a witness in scope, and `Pack(x. M, T, P)` derives $\exists x\, M$ from a derivation of $M[T/x]$. `Unpack(E, x h. P)` opens `P` at the fresh parameter, with `h` standing for the body of the derived existential at that parameter, and its result is scoped below `N`: this is the eigenvariable condition, since the result may leave the scope of the parameter only if it does not mention it. The equality rules are `Reflexivity(t)`, which derives $t = t$, and `Replace(x. M, E, P)`, which takes derivations of $s = t$ and $M[s/x]$ and concludes $M[t/x]$. Both instances are computed by the substitution that Quivers generates for the syntax, which lifts the substituted term under the quantifiers of $M$ and so avoids capture.

The block below states the calculus as the deduction `ND`, with `Proof` the sort `Proofs.Derivation`. The rule `hypothesis` reads entry $i$ of the list from a fact `assumed(Hypothesis(i), A)`.

```qvr
import classical_logic.first_order as L
import logic.judgments as J
import std.data as D
import std.semiring
open L (FirstOrder, Truth, Falsity, Negate, Conjoin, Disjoin, Implies, Forall, Exists, Equal, Function, Predicate, Argument, NoArguments)
open notation L.FirstOrderNotation

export syntax Proofs extends L.FirstOrder
    sorts
        Derivation : object
        Index : data [type=Int]
    constructors
        Opened : Formula -> Derivation
        Hypothesis : Index -> Derivation
        TruthIntro : Derivation
        Explosion : Formula, Derivation -> Derivation
        Conjunction : Derivation, Derivation -> Derivation
        LeftConjunct : Derivation -> Derivation
        RightConjunct : Derivation -> Derivation
        LeftDisjunct : Derivation, Formula -> Derivation
        RightDisjunct : Formula, Derivation -> Derivation
        Cases : Derivation, (h : Derivation).Derivation, (h : Derivation).Derivation -> Derivation
        Implication : Formula, (h : Derivation).Derivation -> Derivation
        Apply : Derivation, Derivation -> Derivation
        Negation : Formula, (h : Derivation).Derivation -> Derivation
        Contradiction : Derivation, Derivation -> Derivation
        Reductio : Formula, (h : Derivation).Derivation -> Derivation
        Generalize : (x : Term).Derivation -> Derivation
        Specialize : Derivation, Term -> Derivation
        Pack : (x : Term).Formula, Term, Derivation -> Derivation
        Unpack : Derivation, (x : Term, h : Derivation).Derivation -> Derivation
        Reflexivity : Term -> Derivation
        Replace : (x : Term).Formula, Derivation, Derivation -> Derivation

deriving (Fold) for Proofs.Derivation

export notation ProofNotation for Proofs
    generalize : "Λ" x ". " P => Generalize(x. P)

open notation ProofNotation

object Domain : FinSet 1

family Formula : Type = FirstOrder.Formula
family Context : Type = D.List[Formula]

#! A natural deduction, a term of the sort `Proofs.Derivation`.
export family Proof : Type = Proofs.Derivation

#! First-order natural deduction at a world: `infer(N, P)` asks for the conclusion of `P` with the
#! parameters `0, ..., N - 1`, and `has(N, P, A)` says that `P` proves `A`.
export deduction ND[W = std.semiring.Boolean] : Domain -> Domain
    constructor infer : Nat, Proofs.Derivation -> Item
    constructor has : Nat, Proofs.Derivation, FirstOrder.Formula -> Item
    constructor assumed : Proofs.Derivation, FirstOrder.Formula -> Item
    constructor root : Nat, Proofs.Derivation -> Item
    constructor answer : FirstOrder.Formula -> Item
    rule read_answer : root(N, P), has(N, P, A) |- answer(A)
    rule hypothesis : infer(N, Hypothesis(I)), assumed(Hypothesis(I), A) |- has(N, Hypothesis(I), A)
    rule assumption : infer(N, Opened(A)) |- has(N, Opened(A), A)
    rule truth : infer(N, TruthIntro) |- has(N, TruthIntro, Truth)
    rule explosion_open[A : FirstOrder.Formula[N]] : infer(N, Explosion(A, P)) |- infer(N, P)
    rule explosion[A : FirstOrder.Formula[N]] : infer(N, Explosion(A, P)), has(N, P, Falsity) |- has(N, Explosion(A, P), A)
    rule conjunction_open_left : infer(N, Conjunction(P, Q)) |- infer(N, P)
    rule conjunction_open_right : infer(N, Conjunction(P, Q)) |- infer(N, Q)
    rule conjunction : infer(N, Conjunction(P, Q)), has(N, P, A), has(N, Q, B) |- has(N, Conjunction(P, Q), Conjoin(A, B))
    rule left_conjunct_open : infer(N, LeftConjunct(P)) |- infer(N, P)
    rule left_conjunct : infer(N, LeftConjunct(P)), has(N, P, Conjoin(A, B)) |- has(N, LeftConjunct(P), A)
    rule right_conjunct_open : infer(N, RightConjunct(P)) |- infer(N, P)
    rule right_conjunct : infer(N, RightConjunct(P)), has(N, P, Conjoin(A, B)) |- has(N, RightConjunct(P), B)
    rule left_disjunct_open[B : FirstOrder.Formula[N]] : infer(N, LeftDisjunct(P, B)) |- infer(N, P)
    rule left_disjunct[B : FirstOrder.Formula[N]] : infer(N, LeftDisjunct(P, B)), has(N, P, A) |- has(N, LeftDisjunct(P, B), Disjoin(A, B))
    rule right_disjunct_open[A : FirstOrder.Formula[N]] : infer(N, RightDisjunct(A, Q)) |- infer(N, Q)
    rule right_disjunct[A : FirstOrder.Formula[N]] : infer(N, RightDisjunct(A, Q)), has(N, Q, B) |- has(N, RightDisjunct(A, Q), Disjoin(A, B))
    rule cases_open : infer(N, Cases(S, p. P[p], q. Q[q])) |- infer(N, S)
    rule cases_open_left : infer(N, Cases(S, p. P[p], q. Q[q])), has(N, S, Disjoin(A, B)) |- infer(N, P[Opened(A)])
    rule cases_open_right : infer(N, Cases(S, p. P[p], q. Q[q])), has(N, S, Disjoin(A, B)) |- infer(N, Q[Opened(B)])
    rule cases : infer(N, Cases(S, p. P[p], q. Q[q])), has(N, S, Disjoin(A, B)), has(N, P[Opened(A)], C), has(N, Q[Opened(B)], C) |- has(N, Cases(S, p. P[p], q. Q[q]), C)
    rule implication_open[A : FirstOrder.Formula[N]] : infer(N, Implication(A, h. P[h])) |- infer(N, P[Opened(A)])
    rule implication[A : FirstOrder.Formula[N]] : infer(N, Implication(A, h. P[h])), has(N, P[Opened(A)], B) |- has(N, Implication(A, h. P[h]), Implies(A, B))
    rule apply_open_major : infer(N, Apply(P, Q)) |- infer(N, P)
    rule apply_open_minor : infer(N, Apply(P, Q)) |- infer(N, Q)
    rule apply : infer(N, Apply(P, Q)), has(N, P, Implies(A, B)), has(N, Q, A) |- has(N, Apply(P, Q), B)
    rule negation_open[A : FirstOrder.Formula[N]] : infer(N, Negation(A, h. P[h])) |- infer(N, P[Opened(A)])
    rule negation[A : FirstOrder.Formula[N]] : infer(N, Negation(A, h. P[h])), has(N, P[Opened(A)], Falsity) |- has(N, Negation(A, h. P[h]), Negate(A))
    rule contradiction_open_major : infer(N, Contradiction(P, Q)) |- infer(N, P)
    rule contradiction_open_minor : infer(N, Contradiction(P, Q)) |- infer(N, Q)
    rule contradiction : infer(N, Contradiction(P, Q)), has(N, P, Negate(A)), has(N, Q, A) |- has(N, Contradiction(P, Q), Falsity)
    rule reductio_open[A : FirstOrder.Formula[N]] : infer(N, Reductio(A, h. P[h])) |- infer(N, P[Opened(Negate(A))])
    rule reductio[A : FirstOrder.Formula[N]] : infer(N, Reductio(A, h. P[h])), has(N, P[Opened(Negate(A))], Falsity) |- has(N, Reductio(A, h. P[h]), A)
    rule generalize_open : infer(N, Generalize(x. P[x])) |- infer(N + 1, P[FirstOrder.Term.var(N)])
    rule generalize : infer(N, Generalize(x. P[x])), has(N + 1, P[FirstOrder.Term.var(N)], M[FirstOrder.Term.var(N)]) |- has(N, Generalize(x. P[x]), Forall(x. M[x]))
    rule specialize_open[T : FirstOrder.Term[N]] : infer(N, Specialize(P, T)) |- infer(N, P)
    rule specialize[T : FirstOrder.Term[N]] : infer(N, Specialize(P, T)), has(N, P, Forall(x. M[x])) |- has(N, Specialize(P, T), M[T])
    rule pack_open[M : FirstOrder.Formula[N], T : FirstOrder.Term[N]] : infer(N, Pack(x. M[x], T, P)) |- infer(N, P)
    rule pack[M : FirstOrder.Formula[N], T : FirstOrder.Term[N]] : infer(N, Pack(x. M[x], T, P)), has(N, P, M[T]) |- has(N, Pack(x. M[x], T, P), Exists(x. M[x]))
    rule unpack_open : infer(N, Unpack(E, x h. P[x, h])) |- infer(N, E)
    rule unpack_body_open : infer(N, Unpack(E, x h. P[x, h])), has(N, E, Exists(x. M[x])) |- infer(N + 1, P[FirstOrder.Term.var(N), Opened(M[FirstOrder.Term.var(N)])])
    rule unpack[C : FirstOrder.Formula[N]] : infer(N, Unpack(E, x h. P[x, h])), has(N, E, Exists(x. M[x])), has(N + 1, P[FirstOrder.Term.var(N), Opened(M[FirstOrder.Term.var(N)])], C) |- has(N, Unpack(E, x h. P[x, h]), C)
    rule reflexivity[T : FirstOrder.Term[N]] : infer(N, Reflexivity(T)) |- has(N, Reflexivity(T), Equal(T, T))
    rule replace_open_equation[M : FirstOrder.Formula[N]] : infer(N, Replace(x. M[x], E, P)) |- infer(N, E)
    rule replace_open[M : FirstOrder.Formula[N]] : infer(N, Replace(x. M[x], E, P)) |- infer(N, P)
    rule replace[M : FirstOrder.Formula[N]] : infer(N, Replace(x. M[x], E, P)), has(N, E, Equal(S, T)), has(N, P, M[S]) |- has(N, Replace(x. M[x], E, P), M[T])

# A term or formula as the check, at a binding depth, that its variables are bound.
family Scope : Type = Int -> Bool !{}

define scope_function(name : String, xs : Scope) : Scope !{} =
    return xs

define scope_variable(i : Int) : Scope !{} =
    return at
where
    define at(d : Int) : Bool !{} =
        return i >= 0 && i < d

define scope_empty() : Scope !{} =
    return any
where
    define any(d : Int) : Bool !{} =
        return true

define scope_cons(first : Scope, rest : Scope) : Scope !{} =
    return at
where
    define at(d : Int) : Bool !{} =
        let head <- first(d)
        let tail <- rest(d)
        return head && tail

define term_scoped(t : FirstOrder.Term, depth : Int) : Bool !{} =
    let check <- FirstOrder.Term.fold[Scope, Scope](scope_function, scope_variable, scope_empty, scope_cons, t)
    check(depth)

define arguments_scoped(xs : FirstOrder.Arguments, depth : Int) : Bool !{} =
    let check <- FirstOrder.Arguments.fold[Scope, Scope](scope_function, scope_variable, scope_empty, scope_cons, xs)
    check(depth)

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

#! Whether `p` is free of `Opened`, the deduction's own name for a discharged hypothesis.
define without_assumed(p : Proof) : Bool !{} =
    Proofs.Derivation.fold[Bool](no, named, yes, formula_then, both, same, same, then_formula, formula_then, three, formula_then, both, formula_then, both, formula_then, same, then_term, formula_term_then, both, term, formula_both, variable, p)
where
    define no(a : Formula) : Bool !{} =
        return false
    define yes() : Bool !{} =
        return true
    define named(i : Int) : Bool !{} =
        return true
    define same(x : Bool) : Bool !{} =
        return x
    define both(x : Bool, y : Bool) : Bool !{} =
        return x && y
    define three(x : Bool, y : Bool, z : Bool) : Bool !{} =
        return x && y && z
    define formula_then(a : Formula, x : Bool) : Bool !{} =
        return x
    define then_formula(x : Bool, a : Formula) : Bool !{} =
        return x
    define then_term(x : Bool, t : FirstOrder.Term) : Bool !{} =
        return x
    define formula_term_then(a : Formula, t : FirstOrder.Term, x : Bool) : Bool !{} =
        return x
    define term(t : FirstOrder.Term) : Bool !{} =
        return true
    define formula_both(a : Formula, x : Bool, y : Bool) : Bool !{} =
        return x && y
    define variable(i : Int) : Bool !{} =
        return true

define same_result(found : D.Option[Formula], expected : Formula) : Bool !{} =
    case found
        D.Some(a) =>
            FirstOrder.Formula.eq(a, expected)
        D.None =>
            return false

define facts(assumptions : Context, proof : Proof, parameters : Int) : ND.WeightedItems !{} =
    let count <- D.length[Formula](assumptions)
    let indices <- D.range(0, count)
    let numbered <- D.zip[Int, Formula](indices, assumptions)
    let start = ND.weighted_cons(ND.infer(parameters, proof), true, ND.weighted_cons(ND.root(parameters, proof), true, ND.weighted_nil))
    D.fold_left[Int * Formula, ND.WeightedItems](add, start, numbered)
where
    define add(items : ND.WeightedItems, entry : Int * Formula) : ND.WeightedItems !{} =
        let (i, a) = entry
        return ND.weighted_cons(ND.assumed(Hypothesis(i), a), true, items)

# The first formula of an item answer(A) the closure holds.
define collect(rows : ND.WeightedItems) : D.Option[Formula] !{} =
    ND.WeightedItems.fold[D.Option[Formula]](u -> D.None, cell, rows)
where
    define cell(row : ND.Item * Bool * D.Option[Formula]) : D.Option[Formula] !{} =
        case row
            (ND.answer(a), true, _) =>
                return D.Some(a)
            (_, _, rest) =>
                return rest
```

## Checking a conclusion

The block below gives the three exported entry points, all with the empty effect row. `infer(assumptions, proof, parameters)` gives the deduction the item `infer(parameters, proof)` and one fact `assumed(Hypothesis(i), a)` for each entry of the list, and it reads the conclusion of the root from the item `answer(A)`. It returns `None` when `parameters` is negative, when an assumption is out of scope for that number of parameters, when the derivation contains `Opened`, or when no rule gives the root a conclusion. `check(assumptions, proof, goal, parameters)` is true exactly when `infer` succeeds with a formula syntactically equal to `goal`. Since bound variables are indices, syntactic equality identifies formulas that differ only in the names of their bound variables.

The module `ClosedProofs` implements the [proof signature](../../../../logic/src/logic/judgments.qvr.md) `logic.judgments.Proofs` for judgments without free term parameters, that is with `parameters` fixed at zero.

Checking is by computation, and the type checker establishes only that the entry points have the stated types. The package does not prove that the rules are sound for evaluation in finite structures, and no test compares the two. The [worked example](../examples/quantified_proofs.qvr.md) tests the scope conditions and the equality rules on accepted and rejected derivations.

```qvr
export define infer(assumptions : Context, proof : Proof, parameters : Int) : D.Option[Formula] !{} =
    let context_ok <- D.all[Formula](valid, assumptions)
    let proof_ok <- without_assumed(proof)
    if parameters >= 0 && context_ok && proof_ok then
        let given <- facts(assumptions, proof, parameters)
        let rows <- ND.closure(given)
        collect(rows)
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
    export family Proof : Type = Proofs.Derivation

    export define same_formula(a : Formula, b : Formula) : Bool !{} =
        FirstOrder.Formula.eq(a, b)

    export define check(assumptions : Context, proof : Proof, goal : Formula) : Bool !{} =
        let found <- infer(assumptions, proof, 0)
        same_result(found, goal)
```

## Tests

The test of the propositional rules gives each rule an instance that the checker accepts and a near miss that it refuses: a hypothesis past the end of the list, a conclusion of the wrong form, a hypothesis read at the wrong type, branches of `Cases` that disagree, `Reductio` without the doubly negated assumption, and a derivation that contains `Opened`. Its last six items provide a formula out of scope to `Explosion`, `LeftDisjunct`, `RightDisjunct`, `Implication`, `Negation`, and `Reductio` inside a derivation that is otherwise in scope, so that each derivation is refused by the scope condition of that rule alone.

The test of the quantifier and equality rules does the same for those rules: a parameter out of scope as an assumption, a witness, a reflexive term, or a discharged formula, a witness that does not match, an existential whose body escapes `Unpack`, an equation that `Replace` cannot use, and a `Specialize` and a `Pack` whose witness is out of scope inside a derivation otherwise in scope. The second item is expected to be false: from the assumption $p(c)$ for a parameter $c$, `Generalize` derives $\forall x\, p(c)$ and not $\forall x\, p(x)$.

The test of case analysis and generalization uses disjuncts that differ and a bound variable that occurs. From $p(a) \vee p(b)$, `Cases` derives $p(b) \vee p(a)$ when each branch injects its own disjunct, and the derivation with the two injections exchanged is refused. From $\forall x\, p(x)$, `Generalize` over `Specialize` at the bound variable derives $\forall x\, p(x)$, while specializing at the constant $a$ does not. The identity derivation under `Generalize` proves $\forall x\, (p(x) \to p(x))$ and does not prove $\forall x\, (p(x) \to p(a))$.

The test of an unpacked hypothesis starts from $\exists x\, p(x)$ and $\forall x\, (p(x) \to q)$. `Unpack` derives $q$ when its body specializes the rule at the fresh parameter and applies it to the opened hypothesis. The checker refuses the body that specializes the rule at the constant $a$, where the opened hypothesis does not match, and the body that returns the opened hypothesis, whose formula mentions the parameter.

Two tests check the eigenvariable condition. In the first, from $\exists x\, p(x)$ and $\exists x\, q(x)$, two nested uses of `Unpack` open two distinct parameters, and the derivation of $\exists x\, (p(x) \wedge q(x))$ is refused at either parameter as the witness, while from $\exists x\, p(x)$ and $\forall x\, q(x)$ the same conclusion is derived. The second compares the conclusions that the checker infers under `Generalize`, where an `Unpack` opens its hypothesis at its own fresh parameter and not at the generalized one: it infers none for $\exists x\, p(x) \vdash \forall y\, p(y)$, and it infers $\forall y\, \exists x\, p(x)$ through the same `Unpack` followed by `Pack`.

```qvr
define fails(assumptions : Context, proof : Proof, parameters : Int) : Bool !{} =
    let found <- infer(assumptions, proof, parameters)
    let some <- D.is_some[Formula](found)
    return not some

define p(t : FirstOrder.Term) : Formula !{} =
    return Predicate("p", Argument(t, NoArguments))

define list1(a : Formula) : Context !{} =
    return D.Cons(a, D.Nil)

define list2(a : Formula, b : Formula) : Context !{} =
    return D.Cons(a, D.Cons(b, D.Nil))

define propositional() : Bool * Bool * Bool * Bool * Bool * Bool * Bool * Bool * Bool * Bool * Bool * Bool * Bool * Bool * Bool * Bool * Bool * Bool * Bool * Bool * Bool * Bool * Bool * Bool * Bool * Bool * Bool * Bool * Bool !{} =
    let a = Function("a", NoArguments)
    let b = Function("b", NoArguments)
    let pa <- p(a)
    let pb <- p(b)
    let h0 = Hypothesis(0)
    let h1 = Hypothesis(1)
    let both <- list2(pa, pb)
    let only_a <- list1(pa)
    let bottom <- list1(Falsity)
    let either <- list1(Disjoin(pa, pa))
    let mixed <- list1(Disjoin(pa, pb))
    let rule <- list2(Implies(pa, pb), pa)
    let refuting <- list2(Negate(pa), pa)
    let negated <- list1(Negate(pa))
    let doubly <- list1(Negate(Negate(pa)))
    let r1 <- check(only_a, h0, pa, 0)
    let r2 <- fails(only_a, h1, 0)
    let r3 <- check(D.Nil, [| TruthIntro |], Truth, 0)
    let r4 <- check(bottom, [| Explosion($pb, $h0) |], pb, 0)
    let r5 <- fails(D.Nil, [| Explosion($pb, TruthIntro) |], 0)
    let r6 <- check(both, [| Conjunction($h0, $h1) |], Conjoin(pa, pb), 0)
    let r7 <- check(both, [| LeftConjunct(Conjunction($h0, $h1)) |], pa, 0)
    let r8 <- check(both, [| RightConjunct(Conjunction($h0, $h1)) |], pb, 0)
    let r9 <- fails(both, [| RightConjunct($h0) |], 0)
    let r10 <- check(only_a, [| LeftDisjunct($h0, $pb) |], Disjoin(pa, pb), 0)
    let r11 <- check(only_a, [| RightDisjunct($pb, $h0) |], Disjoin(pb, pa), 0)
    let r12 <- check(either, [| Cases($h0, h. h, g. g) |], pa, 0)
    let r13 <- fails(mixed, [| Cases($h0, h. h, g. g) |], 0)
    let r14 <- check(D.Nil, [| Implication($pa, h. h) |], Implies(pa, pa), 0)
    let r15 <- check(rule, [| Apply($h0, $h1) |], pb, 0)
    let r16 <- fails(rule, [| Apply($h1, $h0) |], 0)
    let r17 <- check(refuting, [| Contradiction($h0, $h1) |], Falsity, 0)
    let r18 <- check(negated, [| Negation($pa, h. Contradiction($h0, h)) |], Negate(pa), 0)
    let r19 <- check(doubly, [| Reductio($pa, h. Contradiction($h0, h)) |], pa, 0)
    let r20 <- fails(negated, [| Reductio($pa, h. Contradiction($h0, h)) |], 0)
    let r21 <- fails(D.Nil, Opened(Truth), 0)
    let far = FirstOrder.Term.var(5)
    let bad <- p(far)
    let r24 <- fails(bottom, [| Conjunction($h0, Explosion($bad, $h0)) |], 0)
    let r25 <- fails(only_a, [| Conjunction($h0, LeftDisjunct($h0, $bad)) |], 0)
    let r26 <- fails(only_a, [| Conjunction($h0, RightDisjunct($bad, $h0)) |], 0)
    let r27 <- fails(D.Nil, [| Conjunction(TruthIntro, Implication($bad, h. TruthIntro)) |], 0)
    let r28 <- fails(bottom, [| Conjunction($h0, Negation($bad, h. $h0)) |], 0)
    let r29 <- fails(bottom, [| Conjunction($h0, Reductio($bad, h. $h0)) |], 0)
    let r22 <- check(D.Nil, [| Implication($pa, h. TruthIntro) |], Implies(pa, Truth), 0)
    let r23 <- fails(D.Nil, [| Negation($pa, h. h) |], 0)
    return (r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16, r17, r18, r19, r20, r21, r22, r23, r24, r25, r26, r27, r28, r29)

define quantified() : Bool * Bool * Bool * Bool * Bool * Bool * Bool * Bool * Bool * Bool * Bool * Bool * Bool * Bool * Bool * Bool !{} =
    let a = Function("a", NoArguments)
    let b = Function("b", NoArguments)
    let c = FirstOrder.Term.var(0)
    let pa <- p(a)
    let pb <- p(b)
    let pc <- p(c)
    let raised <- p(FirstOrder.Term.var(1))
    let h0 = Hypothesis(0)
    let h1 = Hypothesis(1)
    let all = Forall(pc)
    let some = Exists(pc)
    let on_c <- list1(pc)
    let every <- list1(all)
    let one <- list1(some)
    let grounded <- list1(pa)
    let equation <- list2(Equal(a, b), pa)
    let s2 <- fails(on_c, [| Generalize(x. $h0) |], 0)
    let s3 <- check(on_c, [| Generalize(x. $h0) |], Forall(pc), 1)
    let s5 <- check(every, [| Specialize($h0, $a) |], pa, 0)
    let s6 <- fails(every, [| Specialize($h0, $c) |], 0)
    let s7 <- check(grounded, [| Pack(x. Predicate("p", Argument(x, NoArguments)), $a, $h0) |], some, 0)
    let s8 <- fails(grounded, [| Pack(x. Predicate("p", Argument(x, NoArguments)), $b, $h0) |], 0)
    let s9 <- check(one, [| Unpack($h0, x h. TruthIntro) |], Truth, 0)
    let s10 <- fails(one, [| Unpack($h0, x h. h) |], 0)
    let s12 <- check(D.Nil, [| Reflexivity($a) |], Equal(a, a), 0)
    let s13 <- fails(D.Nil, [| Reflexivity($c) |], 0)
    let s14 <- check(equation, [| Replace(x. Predicate("p", Argument(x, NoArguments)), $h0, $h1) |], pb, 0)
    let s15 <- fails(equation, [| Replace(x. Predicate("p", Argument(x, NoArguments)), $h1, $h1) |], 0)
    let s16 <- fails(D.Nil, [| Implication($pc, h. h) |], 0)
    let s17 <- fails(on_c, Hypothesis(0), 0)
    let s18 <- fails(every, [| Conjunction($h0, Specialize($h0, $c)) |], 0)
    let far = FirstOrder.Term.var(5)
    let s19 <- fails(grounded, [| Conjunction($h0, Pack(x. $pa, $far, $h0)) |], 0)
    return (s2, s3, s5, s6, s7, s8, s9, s10, s12, s13, s14, s15, s16, s17, s18, s19)

# Case analysis with distinct disjuncts and generalization over a variable that occurs, each
# with refused counterparts.
define distinct_cases_and_occurring_variables() : Bool * Bool * Bool * Bool * Bool * Bool !{} =
    let a = Function("a", NoArguments)
    let b = Function("b", NoArguments)
    let pa <- p(a)
    let pb <- p(b)
    let pc <- p(FirstOrder.Term.var(0))
    let h0 = Hypothesis(0)
    let mixed <- list1(Disjoin(pa, pb))
    let every <- list1(Forall(pc))
    let swapped <- check(mixed, [| Cases($h0, h. RightDisjunct($pb, h), g. LeftDisjunct(g, $pa)) |], Disjoin(pb, pa), 0)
    let crossed <- fails(mixed, [| Cases($h0, h. LeftDisjunct(h, $pa), g. RightDisjunct($pb, g)) |], 0)
    let renamed <- check(every, [| Generalize(x. Specialize($h0, x)) |], Forall(pc), 0)
    let vacuous <- check(every, [| Generalize(x. Specialize($h0, $a)) |], Forall(pc), 0)
    let reflexive <- check(D.Nil, [| Generalize(x. Implication(Predicate("p", Argument(x, NoArguments)), h. h)) |], Forall(Implies(pc, pc)), 0)
    let constant <- check(D.Nil, [| Generalize(x. Implication(Predicate("p", Argument(x, NoArguments)), h. h)) |], Forall(Implies(pc, pa)), 0)
    return (swapped, crossed, renamed, vacuous, reflexive, constant)

# An Unpack whose body uses its opened hypothesis: from an existential and a rule over every
# individual, the rule applies at the fresh parameter to the opened body. Its counterparts apply
# the rule at a constant, where the opened body does not match, and conclude a formula that
# mentions the parameter.
define unpack_uses_hypothesis() : Bool * Bool * Bool !{} =
    let a = Function("a", NoArguments)
    let pc <- p(FirstOrder.Term.var(0))
    let q = Predicate("q", NoArguments)
    let h0 = Hypothesis(0)
    let h1 = Hypothesis(1)
    let unpacking <- list2(Exists(pc), Forall(Implies(pc, q)))
    let used <- check(unpacking, [| Unpack($h0, x h. Apply(Specialize($h1, x), h)) |], q, 0)
    let mismatched <- fails(unpacking, [| Unpack($h0, x h. Apply(Specialize($h1, $a), h)) |], 0)
    let escaped <- fails(unpacking, [| Unpack($h0, x h. h) |], 0)
    return (used, mismatched, escaped)

# Soundness of the eigenvariable condition. Two Unpacks open two distinct parameters, so the
# bodies of two existentials are never read at one witness: from ∃x.p(x) and ∃x.q(x) the
# conjunction ∃x.(p(x) ∧ q(x)) is refused, at either witness, while from ∃x.p(x) and ∀x.q(x) it
# is derived.
define two_witnesses() : Bool * Bool * Bool !{} =
    let px <- p(FirstOrder.Term.var(0))
    let qx = Predicate("q", Argument(FirstOrder.Term.var(0), NoArguments))
    let h0 = Hypothesis(0)
    let h1 = Hypothesis(1)
    let two <- list2(Exists(px), Exists(qx))
    let one_witness <- list2(Exists(px), Forall(qx))
    let at_first <- fails(two, [| Unpack($h0, x h. Unpack($h1, y g. Pack(z. Conjoin(Predicate("p", Argument(z, NoArguments)), Predicate("q", Argument(z, NoArguments))), x, Conjunction(h, g)))) |], 0)
    let at_second <- fails(two, [| Unpack($h0, x h. Unpack($h1, y g. Pack(z. Conjoin(Predicate("p", Argument(z, NoArguments)), Predicate("q", Argument(z, NoArguments))), y, Conjunction(h, g)))) |], 0)
    let shared <- check(one_witness, [| Unpack($h0, x h. Pack(z. Conjoin(Predicate("p", Argument(z, NoArguments)), Predicate("q", Argument(z, NoArguments))), x, Conjunction(h, Specialize($h1, x)))) |], Exists(Conjoin(px, qx)), 0)
    return (at_first, at_second, shared)

# An Unpack under a Generalize opens its hypothesis at its own fresh parameter and not at the
# generalized one. The first item is the conclusion the checker infers for the Unpack that
# returns its hypothesis under Generalize, which must be none, since ∃x.p(x) ⊢ ∀y.p(y) is
# unsound; the second is the conclusion of the same Unpack followed by Pack, ∀y.∃x.p(x).
define unpack_under_generalize() : D.Option[Formula] * D.Option[Formula] !{} =
    let px <- p(FirstOrder.Term.var(0))
    let h0 = Hypothesis(0)
    let one <- list1(Exists(px))
    let generalized <- infer(one, [| Generalize(y. Unpack($h0, x h. h)) |], 0)
    let repacked <- infer(one, [| Generalize(y. Unpack($h0, x h. Pack(z. Predicate("p", Argument(z, NoArguments)), x, h))) |], 0)
    return (generalized, repacked)

define unpack_under_generalize_expected() : D.Option[Formula] * D.Option[Formula] !{} =
    let px <- p(FirstOrder.Term.var(0))
    let refused : D.Option[Formula] = D.None
    let repacked : D.Option[Formula] = D.Some(Forall(Exists(px)))
    return (refused, repacked)

test "two unpacked existentials are never read at one witness" =
    expect two_witnesses() == (true, true, true)

test "an Unpack under a Generalize opens its hypothesis at its own parameter" =
    expect unpack_under_generalize() == unpack_under_generalize_expected()

test "an unpacked existential's hypothesis is used at its parameter" =
    expect unpack_uses_hypothesis() == (true, true, true)

test "case analysis reads each disjunct in its own branch and generalization binds the variable that occurs" =
    expect distinct_cases_and_occurring_variables() == (true, true, true, false, true, false)

test "propositional rules accept their instances and refuse near misses" =
    expect propositional() == (true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true)

test "quantifier and equality rules keep scope and the eigenvariable condition" =
    expect quantified() == (true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true)
```

## References

- Gentzen, G. (1935). Untersuchungen über das logische Schließen. I. *Mathematische Zeitschrift*, 39(1), 176–210. [doi:10.1007/BF01201353](https://doi.org/10.1007/BF01201353)
