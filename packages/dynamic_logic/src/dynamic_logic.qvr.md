---
title: "Dynamic predicate logic"
description: "Formulas as relations between assignments, letting an indefinite bind a later pronoun, with entailment as consequence over finite models."
---

A pronoun in one sentence can depend on an indefinite in another, and an account of entailment between sequences of sentences must allow for the dependency. In *A man walks in the park. He whistles*, the pronoun in the second sentence depends on the indefinite in the first, though in first-order logic the quantifier in a translation of the first sentence cannot bind a variable in a translation of the second. In dynamic predicate logic ([Groenendijk and Stokhof, 1991](https://doi.org/10.1007/BF00628304)), a formula denotes a relation between assignments: it relates an input, from which the formula can be processed, to each output that processing may produce. An existential quantifier sets a variable in its outputs, and a later formula can read the value.

This module defines satisfaction of a dynamic judgment in a finite model and packages it as `DPL`, which implements the satisfaction interface of the `logic` package. The package has no proof calculus and no decision procedure, so entailment is consequence over a finite class of models that the caller supplies to `logic.Consequence`. Dynamic entailment is not reflexive or transitive, and it is not monotone under premises added after the others, though a premise added in front preserves it ([Groenendijk and Stokhof, 1991, p. 70](https://doi.org/10.1007/BF00628304)). The tests below check one counterexample to each property.

The propositional dynamic logic of programs, which has program iteration and tests as program constructors, is a different system from dynamic predicate logic, and this package does not cover it.

The formulas, models, and relations are defined in [`dynamic_logic.semantics`](dynamic_logic/semantics.qvr.md), which this module re-exports under the name `dynamic_logic`.

## Entailment

We write $[\![A]\!]$ for the relation between assignments that a formula $A$ denotes in a model $M$, and $;$ for relational composition. A sequence of premises is processed in order, each premise from the outputs of the one before it. A judgment $A_1, \dots, A_n \vdash B$ is satisfied in $M$ when every output of the sequence $A_1 ; \dots ; A_n$, from any assignment to the variables of the judgment, is an input from which $B$ has an output:

$$
M \vDash A_1, \dots, A_n \vdash B \iff \forall g, h\, \bigl((g, h) \in [\![A_1]\!] \mathbin{;} \dots \mathbin{;} [\![A_n]\!] \Rightarrow \exists k\, (h, k) \in [\![B]\!]\bigr).
$$

This is the dynamic entailment of [Groenendijk and Stokhof (1991, Definition 22)](https://doi.org/10.1007/BF00628304), restricted to one model. With no premises, the condition requires that $B$ have an output from every assignment.

The module `DPL` below exports four families and six operations, all pure. `Formula` is the formula type of `dynamic_logic.semantics`, `Context` is a list of formulas read in order, `Model` is `Structure`, and `Value` is either a `Problem` or a list of pairs of assignments. `same_formula` is syntactic equality.

`value(m, a)` returns the relation that `a` denotes in `m`, listed as pairs of assignments to the variables of `a` alone. A pair appears once for each way of reaching its output, so the list may repeat a pair, as when two nested quantifiers bind the same variable. If `m` does not interpret a predicate of `a` at the arity `a` uses, or lists a tuple for it with an entity outside the domain, `value` returns the corresponding `Problem`, which is `Uninterpreted`, `WrongArity`, or `OutsideDomain`.

`satisfies(m, premises, conclusion)` returns `L.Satisfied` or `L.Unsatisfied` according to the displayed condition, quantifying over every assignment of entities of `m` to the variables of the whole judgment. It returns `L.NoValue` when `m` does not interpret some predicate of the judgment or lists a tuple with an entity outside its domain. `single`, `weakenings`, and `cuts` are the list-context operations of `L.ListContexts`, which the law checkers of `logic` use to form the instances of a structural law.

```qvr
import std.data as D
import logic as L
export import dynamic_logic.semantics as Semantics
open Semantics

family DynamicFormula : Type = Formula

module Equality : L.Equality
    export family Formula : Type = DynamicFormula
    export define same_formula(a : DynamicFormula, b : DynamicFormula) : Bool !{} =
        formula_eq(a, b)

#! Dynamic predicate logic: formulas, list contexts read as sequences, finite
#! models, and dynamic satisfaction.
export module DPL
    module Lists = L.ListContexts(Equality)
    export family Formula : Type = DynamicFormula
    export family Context : Type = D.List[DynamicFormula]
    export family Model : Type = Structure
    export family Value : Type = D.Result[Problem, D.List[Assignment * Assignment]]

    export define same_formula(a : DynamicFormula, b : DynamicFormula) : Bool !{} =
        formula_eq(a, b)

    #! The relation a formula denotes, over the assignments to its variables.
    export define value(m : Structure, a : DynamicFormula) : D.Result[Problem, D.List[Assignment * Assignment]] !{} =
        let Domain(size, _) = m
        let problem <- interpreted(m, a)
        case problem
            D.Some(p) =>
                return D.Err(p)
            D.None =>
                let xs <- variables(a, D.Nil)
                let gs <- all_assignments(xs, size)
                D.fold_left[Assignment, D.Result[Problem, D.List[Assignment * Assignment]]](collect, D.Ok(D.Nil), gs)
    where
        define collect(found : D.Result[Problem, D.List[Assignment * Assignment]], g : Assignment) : D.Result[Problem, D.List[Assignment * Assignment]] !{} =
            case found
                D.Err(_) =>
                    return found
                D.Ok(rows) =>
                    let r <- outputs(m, a, g)
                    case r
                        D.Err(p) =>
                            return D.Err(p)
                        D.Ok(hs) =>
                            let row <- D.List.map[Assignment, Assignment * Assignment](h -> (g, h), hs)
                            let more <- D.append[Assignment * Assignment](rows, row)
                            return D.Ok(more)

    #! Dynamic satisfaction, or no value when the model does not interpret a
    #! predicate of the judgment.
    export define satisfies(m : Structure, premises : D.List[DynamicFormula], conclusion : DynamicFormula) : L.Status !{} =
        let Domain(size, _) = m
        let problem <- all_interpreted(m, D.Cons(conclusion, premises))
        case problem
            D.Some(_) =>
                return L.NoValue
            D.None =>
                let xs <- judgment_variables(premises, conclusion)
                let gs <- all_assignments(xs, size)
                let processed <- sequence(premises, m, gs)
                case processed
                    D.Err(_) =>
                        return L.NoValue
                    D.Ok(hs) =>
                        let ok <- every_continues(m, conclusion, hs)
                        case ok
                            D.Err(_) =>
                                return L.NoValue
                            D.Ok(true) =>
                                return L.Satisfied
                            D.Ok(false) =>
                                return L.Unsatisfied

    export define single(a : DynamicFormula) : D.List[DynamicFormula] !{} =
        Lists.single(a)

    export define weakenings(g : D.List[DynamicFormula], a : DynamicFormula) : D.List[D.List[DynamicFormula]] !{} =
        Lists.weakenings(g, a)

    export define cuts(outer : D.List[DynamicFormula], a : DynamicFormula, inner : D.List[DynamicFormula]) : D.List[D.List[DynamicFormula]] !{} =
        Lists.cuts(outer, a, inner)
```

## The structural laws fail

The tests use two models over the domain $\{0, 1\}$. In `mixed`, $P$ holds of $0$ only and $Q$ holds of both entities, while in `full`, $P$ holds of both and $Q$ of neither. The entailment relation `Entails` is consequence over the class that contains these two models, and so a judgment holds in the tests when both models satisfy it. A judgment that `mixed` fails is also invalid in dynamic predicate logic, since one model suffices for a counterexample. The tests check four judgments against the law checkers of `logic`.

1. $\neg Px \wedge \exists x\, Px$ does not entail itself. From an input in which $x$ is outside $P$, the formula resets $x$ to an entity inside $P$, and from that output $\neg Px$ has no output. `DPLLaws.reflexivity` reports this formula as the failing instance. A separate test checks that the relation this formula denotes in `mixed` has one pair, from the one input outside $P$ to the one output inside it.
2. $\exists x\, Px \vdash Px$ holds in both models, since the existential quantifier binds $x$ across the boundary between premise and conclusion. Adding $\exists x\, \neg Px$ after the premise resets $x$ and breaks the binding, and `DPLLaws.monotonicity` reports the weakened judgment as a failure.
3. $\exists y\, Py \vdash \exists x\, Px$ and $\exists x\, Px \vdash Px$ hold in both models, while $\exists y\, Py \vdash Px$ fails in `mixed`, and `DPLLaws.transitivity` reports this last judgment as a failure.
4. A formula without quantifiers is a test in the sense of [`dynamic_logic.semantics`](dynamic_logic/semantics.qvr.md): it relates an input only to itself. The monotonicity checker finds no failure when $Qx$ is added to $Px \wedge Qx \vdash Px$, which illustrates weakening for one judgment in this fragment and does not prove it for the fragment.

The remaining tests concern formulas without a value. A judgment with a predicate $R$ that neither model interprets has no value in either model, so the reflexivity checker reports it as undecided, and it does not count as a counterexample. An application of $P$ to two variables has the value `WrongArity("P", 2)` in `mixed`. A judgment evaluated in a model that lists a tuple with an entity outside its domain likewise has no value. The last test checks, for three verdicts of `Entails`, that none both holds and is refuted.

```qvr
#! Domain {0, 1}; P holds of 0 only, Q of both.
define mixed() : Structure !{} =
    return Domain(2, D.Cons(("P", D.Cons(D.Cons(0, D.Nil), D.Nil)), D.Cons(("Q", D.Cons(D.Cons(0, D.Nil), D.Cons(D.Cons(1, D.Nil), D.Nil))), D.Nil)))

#! Domain {0, 1}; P holds of both, Q of neither.
define full() : Structure !{} =
    return Domain(2, D.Cons(("P", D.Cons(D.Cons(0, D.Nil), D.Cons(D.Cons(1, D.Nil), D.Nil))), D.Cons(("Q", (D.Nil : D.List[D.List[Int]])), D.Nil)))

module Class : L.ModelClass
    export family Model : Type = Structure
    export define members() : D.List[Structure] !{} =
        let m <- mixed()
        let n <- full()
        return D.Cons(m, D.Cons(n, D.Nil))

module Entails = L.Consequence(DPL, Class)
module DPLLaws = L.Laws(Entails, DPL)
module DPLVerdicts = L.VerdictLaws(Entails)

define px() : Formula !{} =
    return Pred("P", More("x", NoVars))

define py() : Formula !{} =
    return Pred("P", More("y", NoVars))

define unstable() : Formula !{} =
    let p <- px()
    return And(Not(p), Exists("x", p))

define reflexivity_fails() : Bool !{} =
    let a <- unstable()
    let p <- px()
    let found <- DPLLaws.reflexivity(D.Cons(p, D.Cons(a, D.Nil)))
    case found
        L.Fails(b) =>
            formula_eq(b, a)
        _ =>
            return false

define binding_across_sentences() : Bool !{} =
    let p <- px()
    let v <- Entails.entails(D.Cons(Exists("x", p), D.Nil), p)
    Entails.holds(v)

define monotonicity_fails() : Bool !{} =
    let p <- px()
    let ex = Exists("x", p)
    let other = Exists("x", Not(p))
    let base = D.Cons((D.Cons(ex, D.Nil), p), D.Nil)
    let found <- DPLLaws.monotonicity(base, D.Cons(other, D.Nil))
    case found
        L.Fails((D.Cons(first, D.Cons(second, D.Nil)), _)) =>
            let a <- formula_eq(first, ex)
            let b <- formula_eq(second, other)
            return a && b
        _ =>
            return false

define transitivity_fails() : Bool !{} =
    let p <- px()
    let q <- py()
    let ex = Exists("x", p)
    let ey = Exists("y", q)
    let cut = D.Cons((D.Cons(ey, D.Nil), ex, D.Cons(ex, D.Nil), p), D.Nil)
    let found <- DPLLaws.transitivity(cut)
    case found
        L.Fails((D.Cons(premise, D.Nil), conclusion)) =>
            let a <- formula_eq(premise, ey)
            let b <- formula_eq(conclusion, p)
            return a && b
        _ =>
            return false

define static_fragment_monotone() : Bool !{} =
    let p <- px()
    let q = Pred("Q", More("x", NoVars))
    let base = D.Cons((D.Cons(And(p, q), D.Nil), p), D.Nil)
    let found <- DPLLaws.monotonicity(base, D.Cons(q, D.Nil))
    L.clean[D.List[Formula] * Formula](found)

define relation_size() : Int !{} =
    let m <- mixed()
    let a <- unstable()
    let r <- DPL.value(m, a)
    case r
        D.Ok(pairs) =>
            D.length[Assignment * Assignment](pairs)
        D.Err(_) =>
            return -1

define uninterpreted() : Bool !{} =
    let r = Pred("R", More("x", NoVars))
    let found <- DPLLaws.reflexivity(D.Cons(r, D.Nil))
    let m <- mixed()
    let v <- DPL.value(m, r)
    let s <- DPL.satisfies(m, D.Cons(r, D.Nil), r)
    case (found, v)
        (L.Undecided(_), D.Err(Uninterpreted("R"))) =>
            return s == L.NoValue
        _ =>
            return false

define wrong_arity() : Bool !{} =
    let m <- mixed()
    let v <- DPL.value(m, Pred("P", More("x", More("y", NoVars))))
    case v
        D.Err(WrongArity("P", 2)) =>
            return true
        _ =>
            return false

define stray_tuple() : Bool !{} =
    let p <- px()
    let m = Domain(2, D.Cons(("P", D.Cons(D.Cons(5, D.Nil), D.Nil)), D.Nil))
    let v <- DPL.value(m, p)
    let s <- DPL.satisfies(m, D.Cons(p, D.Nil), p)
    case v
        D.Err(OutsideDomain("P", 5)) =>
            return s == L.NoValue
        _ =>
            return false

define verdicts_exclusive() : Bool !{} =
    let p <- px()
    let a <- unstable()
    let r = Pred("R", More("x", NoVars))
    let v <- Entails.entails(D.Cons(Exists("x", p), D.Nil), p)
    let w <- Entails.entails(D.Cons(a, D.Nil), a)
    let u <- Entails.entails(D.Cons(r, D.Nil), r)
    let found <- DPLVerdicts.exclusive(D.Cons(v, D.Cons(w, D.Cons(u, D.Nil))))
    L.clean[L.Survey[Structure]](found)

test "DPL is not reflexive: ¬Px ∧ ∃x Px does not entail itself" =
    expect reflexivity_fails()

test "an existential binds across the sentence boundary" =
    expect binding_across_sentences()

test "DPL is not monotone" =
    expect monotonicity_fails()

test "DPL is not transitive" =
    expect transitivity_fails()

test "the static fragment keeps weakening" =
    expect static_fragment_monotone()

test "¬Px ∧ ∃x Px relates the one input outside P to the one output inside" =
    expect relation_size() == 1

test "an uninterpreted predicate has no value, and is not a counterexample" =
    expect uninterpreted()
    expect wrong_arity()

test "a tuple outside the domain leaves a judgment without value" =
    expect stray_tuple()

test "no verdict both holds and is refuted" =
    expect verdicts_exclusive()
```

## Package references

- Groenendijk, J., & Stokhof, M. (1991). Dynamic predicate logic. *Linguistics and Philosophy*, 14(1), 39–100. [doi:10.1007/BF00628304](https://doi.org/10.1007/BF00628304)
  Cited in [`dynamic_logic`](dynamic_logic.qvr.md) and [`dynamic_logic.semantics`](dynamic_logic/semantics.qvr.md).
