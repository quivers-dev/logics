---
title: "Dynamic predicate logic"
description: "Formulas as relations between assignments, letting an indefinite bind a later pronoun, with entailment as consequence over finite models."
---

In *a man walks in the park; he whistles*, the pronoun in the second sentence depends on the indefinite in the first,
though in first-order logic the quantifier of a translation of the first sentence cannot bind a variable of the second.
In dynamic predicate logic ([Groenendijk and Stokhof, 1991](https://doi.org/10.1007/BF00628304)) a formula denotes a
relation between assignments, the inputs from which it can be processed and the outputs it produces, and an
existential quantifier sets a variable in its outputs, which a later formula can read.

This package defines the formulas and finite models of dynamic predicate logic and its notion of entailment. The logic
has models and no decision procedure, so its entailment is consequence over a given finite class of models,
built by `logic.Consequence`. It is not reflexive, monotone, or transitive, which the tests below exhibit.

The formulas, models and relations are in [`dynamic_logic.semantics`](dynamic_logic/semantics.qvr.md), which this
module gathers under the name `dynamic_logic`.

## Entailment

A sequence of premises is processed in order, each from the outputs of the last. A judgment $A_1, \dots, A_n \vdash B$
is satisfied in a model when every output of the sequence $A_1 ; \dots ; A_n$ from any assignment to the judgment's
variables is an input from which $B$ has an output:

$$
M \vDash A_1, \dots, A_n \vdash B \iff \forall g, h\, \bigl((g, h) \in [\![A_1]\!] \mathbin{;} \dots \mathbin{;} [\![A_n]\!] \Rightarrow \exists k\, (h, k) \in [\![B]\!]\bigr).
$$

This is the dynamic entailment of Groenendijk and Stokhof (1991). The value of a formula in a model is the relation it
denotes, listed as pairs of assignments to its own variables. A pair appears once for each way of reaching its output, so
the list may repeat a pair, as when two nested quantifiers bind the same variable.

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
                let rows <- D.List.map[Assignment, D.List[Assignment * Assignment]](pairs, gs)
                let flat <- D.concat[Assignment * Assignment](rows)
                return D.Ok(flat)
    where
        define pairs(g : Assignment) : D.List[Assignment * Assignment] !{} =
            let hs <- outputs(m, a, g)
            D.List.map[Assignment, Assignment * Assignment](h -> (g, h), hs)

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
                let hs <- sequence(premises, m, gs)
                let ok <- every_continues(m, conclusion, hs)
                if ok then
                    return L.Satisfied
                else
                    return L.Unsatisfied

    export define single(a : DynamicFormula) : D.List[DynamicFormula] !{} =
        Lists.single(a)

    export define weakenings(g : D.List[DynamicFormula], a : DynamicFormula) : D.List[D.List[DynamicFormula]] !{} =
        Lists.weakenings(g, a)

    export define cuts(outer : D.List[DynamicFormula], a : DynamicFormula, inner : D.List[DynamicFormula]) : D.List[D.List[DynamicFormula]] !{} =
        Lists.cuts(outer, a, inner)
```

## The structural laws fail

The tests use two models over $\{0, 1\}$: in `mixed`, $P$ holds of $0$ only and $Q$ of both; in `full`, $P$ holds of
both and $Q$ of neither. Entailment is consequence in both.

- $\neg Px \wedge \exists x\, Px$ does not entail itself. From an input with $x$ outside $P$, the formula resets $x$
  into $P$, and from that output $\neg Px$ has no output.
- $\exists x\, Px \vdash Px$ holds, since the existential binds $x$ across the boundary between premise and
  conclusion. Adding $\exists x\, \neg Px$ after the premise resets $x$ and breaks the binding, so monotonicity fails.
- $\exists y\, Py \vdash \exists x\, Px$ and $\exists x\, Px \vdash Px$ hold, while $\exists y\, Py \vdash Px$ does not,
  so transitivity fails.
- Formulas without quantifiers are tests, and among them weakening holds: $Px \wedge Qx \vdash Px$ survives adding
  $Qx$.

A judgment with a predicate neither model interprets is unvalued. It is undecided under reflexivity, and not a
counterexample.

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
    return Pred("P", D.Cons("x", D.Nil))

define py() : Formula !{} =
    return Pred("P", D.Cons("y", D.Nil))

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
    let q = Pred("Q", D.Cons("x", D.Nil))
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
    let r = Pred("R", D.Cons("x", D.Nil))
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
    let v <- DPL.value(m, Pred("P", D.Cons("x", D.Cons("y", D.Nil))))
    case v
        D.Err(WrongArity("P", 2)) =>
            return true
        _ =>
            return false

define verdicts_exclusive() : Bool !{} =
    let p <- px()
    let a <- unstable()
    let r = Pred("R", D.Cons("x", D.Nil))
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

test "no verdict both holds and is refuted" =
    expect verdicts_exclusive()
```

## Package references

- Groenendijk, J., & Stokhof, M. (1991). Dynamic predicate logic. *Linguistics and Philosophy*, 14(1), 39–100. [doi:10.1007/BF00628304](https://doi.org/10.1007/BF00628304)
  Cited in [`dynamic_logic`](dynamic_logic.qvr.md).
