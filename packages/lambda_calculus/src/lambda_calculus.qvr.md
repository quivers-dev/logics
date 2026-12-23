---
title: "The simply typed lambda calculus"
description: "Checks Church terms, infers principal types for Curry terms, normalizes, and searches for proofs, reading types as intuitionistic formulas."
---

The simply typed lambda calculus of [Church (1940)](https://doi.org/10.2307/2266170) has two readings. Read as a programming language, its terms reduce to normal forms. Read as a logic, a type is a formula, a context of types is a list of premises, and a term of type $A$ in context $\Gamma$ is a proof of $\Gamma \vdash A$.

This package gives both readings for the calculus with arrow types, product types and a unit type, so that the logic is the intuitionistic logic of implication, conjunction and truth. Sum types and an empty type (that is, disjunction and falsity), polymorphism and dependent types are outside it.

A term may carry the type of each bound variable on its binder, as in Church's formulation, or leave it out, as in Curry's. Both are terms of one syntax, in which a binder carries an annotation that is given or omitted. A *Church term* has every binder annotated and is checked by a structural recursion that needs no unification. A *Curry term* has no annotation and is checked by type inference. The two logics `Church` and `Curry` differ only in which terms they take as proofs, and erasure and elaboration translate proofs between them.

## The parts

The calculus is built in eight modules, which this one re-exports under the name `lambda_calculus`. Each of them explains what it defines.

1. [`lambda_calculus.syntax`](lambda_calculus/syntax.qvr.md) declares types and terms, the reduction rules as oriented equations, signatures of constants, and erasure.
2. [`lambda_calculus.checking`](lambda_calculus/checking.qvr.md) checks Church terms and says why a term has no type.
3. [`lambda_calculus.unification`](lambda_calculus/unification.qvr.md) gives inference variables and the unifier.
4. [`lambda_calculus.generalization`](lambda_calculus/generalization.qvr.md) names undetermined inference variables and annotates omitted binders.
5. [`lambda_calculus.reduction`](lambda_calculus/reduction.qvr.md) gives leftmost outermost reduction under a bound.
6. [`lambda_calculus.typing`](lambda_calculus/typing.qvr.md) infers principal types, elaborates Curry terms into Church terms, and normalizes typable terms.
7. [`lambda_calculus.inhabitation`](lambda_calculus/inhabitation.qvr.md) decides inhabitation with a contraction-free sequent calculus.
8. [`lambda_calculus.models`](lambda_calculus/models.qvr.md) gives set models and satisfaction.

This module reads the calculus as two logics, `Church` and `Curry`, and gives erasure and elaboration as translations of proofs between them. The imports below re-export the eight modules and open them.

```qvr
import std.data as D
import logic as L
import logic.translation as T
export import lambda_calculus.syntax as Terms
export import lambda_calculus.checking as Check
export import lambda_calculus.unification as Unification
export import lambda_calculus.generalization
export import lambda_calculus.reduction as Reduce
export import lambda_calculus.typing as Infer
export import lambda_calculus.inhabitation as ProofSearch
export import lambda_calculus.models as SetModels
open Terms
open Check
open Unification
open Reduce
open Infer
open ProofSearch
open SetModels
```

## Two logics

`Logic(P)` is the calculus read as a logic, with the proofs and the checker of a discipline `P`. Formulas are types, contexts are lists of types, a verdict is the outcome of inhabitation search, and the models are set models, whose value for a type is its size when the model gives it one. Search decides inhabitation, so a verdict holds or is refuted unless search stops at its limits, and it is refuted exactly when search finds nothing. The witness of a verdict that holds is the term found, which `proof_of` converts to a proof of the discipline. The context operations `single`, `weakenings` and `cuts` are those of `L.ListContexts`.

A `Discipline` supplies `check` and `proof_of`. `ChurchDiscipline` takes annotated terms as proofs, checks them with `PureChecking.checks` and returns a found term unchanged. `CurryDiscipline` takes bare terms as proofs: its `check` refuses a term with any annotation and otherwise calls `Pure.has_type`, and its `proof_of` erases the found term. `Church` and `Curry` are `Logic` applied to these two disciplines, and both are stated without constants. The checker of each discipline shares no code with search, so the agreement between them that the tests examine is not built in.

```qvr
#! Which terms are proofs, how they are checked, and how a found Church term
#! becomes one.
export signature Discipline
    define check(ctx : D.List[Lambda.Type], t : Lambda.Term, goal : Lambda.Type) : Bool !{}
    define proof_of(t : Lambda.Term) : Lambda.Term !{}

family TypeFormula : Type = Lambda.Type

#! Equality of types.
export module TypeEquality : L.Equality
    export family Formula : Type = TypeFormula
    export define same_formula(a : Lambda.Type, b : Lambda.Type) : Bool !{} =
        Lambda.Type.eq(a, b)

#! The calculus as a logic with the proofs of a discipline.
export module Logic(P : Discipline)
    module Lists = L.ListContexts(TypeEquality)
    export family Formula : Type = TypeFormula
    export family Context : Type = D.List[Lambda.Type]
    export family Verdict : Type = Search
    export family Proof : Type = Lambda.Term
    export family Model : Type = Sizes
    export family Value : Type = D.Option[Int]

    export define same_formula(a : Lambda.Type, b : Lambda.Type) : Bool !{} =
        Lambda.Type.eq(a, b)

    export define entails(premises : D.List[Lambda.Type], conclusion : Lambda.Type) : Search !{} =
        inhabit(premises, conclusion)

    export define holds(v : Search) : Bool !{} =
        case v
            Found(_) =>
                return true
            Empty =>
                return false
            Incomplete(_) =>
                return false
            RefusedQuery(_) =>
                return false
            Unread(_) =>
                return false

    export define refuted(v : Search) : Bool !{} =
        case v
            Found(_) =>
                return false
            Empty =>
                return true
            Incomplete(_) =>
                return false
            RefusedQuery(_) =>
                return false
            Unread(_) =>
                return false

    export define witness(v : Search) : D.Option[Lambda.Term] !{} =
        case v
            Found(t) =>
                let p <- P.proof_of(t)
                return D.Some(p)
            Empty =>
                return D.None
            Incomplete(_) =>
                return D.None
            RefusedQuery(_) =>
                return D.None
            Unread(_) =>
                return D.None

    export define check(premises : D.List[Lambda.Type], proof : Lambda.Term, conclusion : Lambda.Type) : Bool !{} =
        P.check(premises, proof, conclusion)

    export define single(a : Lambda.Type) : D.List[Lambda.Type] !{} =
        Lists.single(a)

    export define weakenings(g : D.List[Lambda.Type], a : Lambda.Type) : D.List[D.List[Lambda.Type]] !{} =
        Lists.weakenings(g, a)

    export define cuts(outer : D.List[Lambda.Type], a : Lambda.Type, inner : D.List[Lambda.Type]) : D.List[D.List[Lambda.Type]] !{} =
        Lists.cuts(outer, a, inner)

    export define value(m : Sizes, a : Lambda.Type) : D.Option[Int] !{} =
        cardinality(m, a)

    export define satisfies(m : Sizes, premises : D.List[Lambda.Type], conclusion : Lambda.Type) : L.Status !{} =
        satisfied(m, premises, conclusion)

#! Annotated terms as proofs.
export module ChurchDiscipline : Discipline
    export define check(ctx : D.List[Lambda.Type], t : Lambda.Term, goal : Lambda.Type) : Bool !{} =
        PureChecking.checks(ctx, t, goal)
    export define proof_of(t : Lambda.Term) : Lambda.Term !{} =
        return t

#! Bare terms as proofs.
export module CurryDiscipline : Discipline
    export define check(ctx : D.List[Lambda.Type], t : Lambda.Term, goal : Lambda.Type) : Bool !{} =
        let unannotated <- plain(t)
        if unannotated then
            Pure.has_type(ctx, t, goal)
        else
            return false
    export define proof_of(t : Lambda.Term) : Lambda.Term !{} =
        erase(t)

#! Intuitionistic logic of implication, conjunction and truth, with Church
#! terms as proofs.
export module Church = Logic(ChurchDiscipline)

#! The same logic with Curry terms as proofs.
export module Curry = Logic(CurryDiscipline)
```

## Erasure and elaboration

`Erase` translates a Church proof of $\Gamma \vdash A$ into a Curry proof of the same judgment, and it never fails. `Elaborate` translates a Curry proof back with `Pure.elaborate`. It refuses a term that has no type, or that does not have the goal type, and returns the reason as a `Problem` of [`lambda_calculus.unification`](lambda_calculus/unification.qvr.md). Both leave types and contexts unchanged.

```qvr
#! Erasure, from Church proofs to Curry proofs.
export module Erase
    export family Source : Type = TypeFormula
    export family Target : Type = TypeFormula
    export family SourceContext : Type = D.List[Lambda.Type]
    export family TargetContext : Type = D.List[Lambda.Type]
    export family SourceProof : Type = Lambda.Term
    export family TargetProof : Type = Lambda.Term
    export family Problem : Type = Unification.Problem
    export define formula(a : Lambda.Type) : D.Result[Problem, Lambda.Type] !{} =
        return D.Ok(a)
    export define context(g : D.List[Lambda.Type]) : D.Result[Problem, D.List[Lambda.Type]] !{} =
        return D.Ok(g)
    export define proof(g : D.List[Lambda.Type], p : Lambda.Term, a : Lambda.Type) : D.Result[Problem, Lambda.Term] !{} =
        let t <- erase(p)
        return D.Ok(t)

#! Elaboration, from Curry proofs to Church proofs.
export module Elaborate
    export family Source : Type = TypeFormula
    export family Target : Type = TypeFormula
    export family SourceContext : Type = D.List[Lambda.Type]
    export family TargetContext : Type = D.List[Lambda.Type]
    export family SourceProof : Type = Lambda.Term
    export family TargetProof : Type = Lambda.Term
    export family Problem : Type = Unification.Problem
    export define formula(a : Lambda.Type) : D.Result[Problem, Lambda.Type] !{} =
        return D.Ok(a)
    export define context(g : D.List[Lambda.Type]) : D.Result[Problem, D.List[Lambda.Type]] !{} =
        return D.Ok(g)
    export define proof(g : D.List[Lambda.Type], p : Lambda.Term, a : Lambda.Type) : D.Result[Problem, Lambda.Term] !{} =
        Pure.elaborate(g, p, a)
```

## Tests

The tests apply the law checkers of `logic` to five sample types, seven sample judgments and three set models. Each claim below is thus a claim about those samples.

Reflexivity holds for both logics on the sample types, monotonicity holds for `Church` when modus ponens is weakened by each sample type, and transitivity holds for `Curry` on two cuts. Search agrees with the checker of each logic on the seven judgments. `Church` search proves the first five (modus ponens, the constant function, the swap of a product, currying and truth) and refutes $a \vdash b$ and Peirce's law, and no verdict both holds and is refuted.

What search proves is satisfied in each of the three models. The completeness checker fails on exactly one judgment, Peirce's law, which the three models satisfy and search does not prove, so set models satisfy more than the calculus proves. A model that does not size $b$ gives $a \to b$ no value, and the soundness checker reports the judgment as undecided in that model.

The remaining tests concern the two disciplines. `Curry` accepts the bare S combinator at its type and `Church` refuses it. Elaborating S gives a term that `Church` accepts and `Curry` refuses, and whose erasure is S. Erasure preserves the five proofs that search finds, and elaboration preserves their erasures together with S. Elaborating the self-application $\lambda x.\, x\, x$ at $a \to a$ is refused with `Cyclic`.

```qvr
module ChurchLaws = L.Laws(Church, Church)
module CurryLaws = L.Laws(Curry, Curry)
module ChurchSearch = L.SearchLaws(Church)
module CurrySearch = L.SearchLaws(Curry)
module ChurchVerdicts = L.VerdictLaws(Church)
module Erasure = T.ProofLaws(Church, Curry, Erase)
module Elaboration = T.ProofLaws(Curry, Church, Elaborate)

define a() : Lambda.Type !{} =
    return Base("a")

define b() : Lambda.Type !{} =
    return Base("b")

define samples() : D.List[Lambda.Type] !{} =
    let x <- a()
    let y <- b()
    return D.Cons(x, D.Cons(Arrow(x, y), D.Cons(Arrow(Arrow(x, y), x), D.Cons(Product(x, y), D.Cons(Unit, D.Nil)))))

# Peirce's law ((a → b) → a) → a.
define peirce() : Lambda.Type !{} =
    let x <- a()
    let y <- b()
    return Arrow(Arrow(Arrow(x, y), x), x)

define judgments() : D.List[D.List[Lambda.Type] * Lambda.Type] !{} =
    let x <- a()
    let y <- b()
    let p <- peirce()
    let empty = (D.Nil : D.List[Lambda.Type])
    let modus = (D.Cons(Arrow(x, y), D.Cons(x, D.Nil)), y)
    let constant = (empty, Arrow(y, Arrow(x, y)))
    let swap = (D.Cons(Product(x, y), D.Nil), Product(y, x))
    let curry = (empty, Arrow(Arrow(Product(x, y), x), Arrow(x, Arrow(y, x))))
    let truth = (empty, Unit)
    let missing = (D.Cons(x, D.Nil), y)
    return D.Cons(modus, D.Cons(constant, D.Cons(swap, D.Cons(curry, D.Cons(truth, D.Cons(missing, D.Cons((empty, p), D.Nil)))))))

define models() : D.List[Sizes] !{} =
    let one = Sized(D.Cons(("a", 1), D.Cons(("b", 2), D.Nil)), D.Nil)
    let empty_b = Sized(D.Cons(("a", 2), D.Cons(("b", 0), D.Nil)), D.Nil)
    let empty_a = Sized(D.Cons(("a", 0), D.Cons(("b", 3), D.Nil)), D.Nil)
    return D.Cons(one, D.Cons(empty_b, D.Cons(empty_a, D.Nil)))

define laws_hold() : Bool !{} =
    let xs <- samples()
    let r1 <- ChurchLaws.reflexivity(xs)
    let r2 <- CurryLaws.reflexivity(xs)
    let x <- a()
    let y <- b()
    let base = D.Cons((D.Cons(Arrow(x, y), D.Cons(x, D.Nil)), y), D.Nil)
    let m1 <- ChurchLaws.monotonicity(base, xs)
    let m2 <- CurryLaws.monotonicity(base, xs)
    let cut = D.Cons((D.Cons(x, D.Nil), x, D.Cons(Arrow(x, y), D.Cons(x, D.Nil)), y), D.Cons((D.Cons(Product(x, y), D.Nil), y, D.Cons(y, D.Nil), Product(y, y)), D.Nil))
    let t1 <- CurryLaws.transitivity(cut)
    let t2 <- ChurchLaws.transitivity(cut)
    let a1 <- L.clean[Lambda.Type](r1)
    let a2 <- L.clean[Lambda.Type](r2)
    let a3 <- L.clean[D.List[Lambda.Type] * Lambda.Type](m1)
    let a4 <- L.clean[D.List[Lambda.Type] * Lambda.Type](t1)
    let a5 <- L.clean[D.List[Lambda.Type] * Lambda.Type](m2)
    let a6 <- L.clean[D.List[Lambda.Type] * Lambda.Type](t2)
    return a1 && a2 && a3 && a4 && a5 && a6

define search_agrees() : Bool !{} =
    let js <- judgments()
    let c1 <- ChurchSearch.agreement(js)
    let c2 <- CurrySearch.agreement(js)
    let ok1 <- L.clean[D.List[Lambda.Type] * Lambda.Type](c1)
    let ok2 <- L.clean[D.List[Lambda.Type] * Lambda.Type](c2)
    return ok1 && ok2

define verdicts() : D.List[Bool] !{} =
    let js <- judgments()
    D.List.map[D.List[Lambda.Type] * Lambda.Type, Bool](decide, js)
where
    define decide(judgment : D.List[Lambda.Type] * Lambda.Type) : Bool !{} =
        let (g, goal) = judgment
        let v <- Church.entails(g, goal)
        Church.holds(v)

define decided() : Bool !{} =
    let vs <- verdicts()
    case vs
        D.Cons(true, D.Cons(true, D.Cons(true, D.Cons(true, D.Cons(true, D.Cons(false, D.Cons(false, D.Nil))))))) =>
            return true
        _ =>
            return false

define verdicts_exclusive() : Bool !{} =
    let js <- judgments()
    let vs <- D.List.map[D.List[Lambda.Type] * Lambda.Type, Search](verdict, js)
    let found <- ChurchVerdicts.exclusive(vs)
    L.clean[Search](found)
where
    define verdict(judgment : D.List[Lambda.Type] * Lambda.Type) : Search !{} =
        let (g, goal) = judgment
        Church.entails(g, goal)

define sound_in_set_models() : Bool !{} =
    let js <- judgments()
    let ms <- models()
    let found <- ChurchSearch.soundness(js, ms)
    L.clean[D.List[Lambda.Type] * Lambda.Type](found)

# Peirce's law is satisfied in every set model and has no proof.
define peirce_separates() : Bool !{} =
    let js <- judgments()
    let ms <- models()
    let found <- ChurchSearch.completeness(js, ms)
    let p <- peirce()
    case found
        L.Fails((D.Nil, goal)) =>
            Lambda.Type.eq(goal, p)
        _ =>
            return false

# A model that does not size b gives no value, and soundness is undecided.
define unsized() : Bool !{} =
    let x <- a()
    let y <- b()
    let m = Sized(D.Cons(("a", 1), D.Nil), D.Nil)
    let s <- Church.satisfies(m, D.Cons(Arrow(x, y), D.Cons(x, D.Nil)), y)
    let v <- Church.value(m, Arrow(x, y))
    let judgment = D.Cons((D.Cons(Arrow(x, y), D.Cons(x, D.Nil)), y), D.Nil)
    let found <- ChurchSearch.soundness(judgment, D.Cons(m, D.Nil))
    case (found, v)
        (L.Undecided(_), D.None) =>
            return s == L.NoValue
        _ =>
            return false

# S = λx. λy. λz. x z (y z), bare.
define s_combinator() : Lambda.Term !{} =
    let x = Lambda.Term.var(2)
    let y = Lambda.Term.var(1)
    let z = Lambda.Term.var(0)
    return Lam(Omitted, Lam(Omitted, Lam(Omitted, App(App(x, z), App(y, z)))))

define s_type() : Lambda.Type !{} =
    let x <- a()
    let y <- b()
    let c = Base("c")
    return Arrow(Arrow(x, Arrow(y, c)), Arrow(Arrow(x, y), Arrow(x, c)))

define disciplines() : Bool * Bool !{} =
    let s <- s_combinator()
    let t <- s_type()
    let curry <- Curry.check(D.Nil, s, t)
    let church <- Church.check(D.Nil, s, t)
    return (curry, church)

define elaboration_roundtrip() : Bool !{} =
    let s <- s_combinator()
    let t <- s_type()
    let found <- Elaborate.proof(D.Nil, s, t)
    case found
        D.Ok(church) =>
            let ok <- Church.check(D.Nil, church, t)
            let back <- erase(church)
            let same <- Lambda.Term.eq(back, s)
            let curry <- Curry.check(D.Nil, church, t)
            return ok && same && (not curry)
        D.Err(_) =>
            return false

define proof_cases() : D.List[D.List[Lambda.Type] * Lambda.Term * Lambda.Type] !{} =
    let js <- judgments()
    D.filter_map[D.List[Lambda.Type] * Lambda.Type, D.List[Lambda.Type] * Lambda.Term * Lambda.Type](proved, js)
where
    define proved(judgment : D.List[Lambda.Type] * Lambda.Type) : D.Option[D.List[Lambda.Type] * Lambda.Term * Lambda.Type] !{} =
        let (g, goal) = judgment
        let v <- Church.entails(g, goal)
        let w <- Church.witness(v)
        case w
            D.Some(p) =>
                return D.Some((g, p, goal))
            D.None =>
                return D.None

define erasure_preserves() : Bool * Int !{} =
    let cs <- proof_cases()
    let n <- D.length[D.List[Lambda.Type] * Lambda.Term * Lambda.Type](cs)
    let found <- Erasure.preserved(cs)
    let ok <- L.clean[D.List[Lambda.Type] * Lambda.Term * Lambda.Type](found)
    return (ok, n)

define elaboration_preserves() : Bool !{} =
    let s <- s_combinator()
    let t <- s_type()
    let cs <- proof_cases()
    let bare_cases <- D.List.map[D.List[Lambda.Type] * Lambda.Term * Lambda.Type, D.List[Lambda.Type] * Lambda.Term * Lambda.Type](erase_proof, cs)
    let empty = (D.Nil : D.List[Lambda.Type])
    let found <- Elaboration.preserved(D.Cons((empty, s, t), bare_cases))
    L.clean[D.List[Lambda.Type] * Lambda.Term * Lambda.Type](found)
where
    define erase_proof(instance : D.List[Lambda.Type] * Lambda.Term * Lambda.Type) : D.List[Lambda.Type] * Lambda.Term * Lambda.Type !{} =
        let (g, p, goal) = instance
        let q <- erase(p)
        return (g, q, goal)

define self_application() : Lambda.Term !{} =
    return Lam(Omitted, App(Lambda.Term.var(0), Lambda.Term.var(0)))

# λx. x x has no simple type: elaboration refuses it, naming the cycle.
define self_application_refused() : Bool !{} =
    let x <- a()
    let t <- self_application()
    let found <- Elaborate.proof(D.Nil, t, Arrow(x, x))
    case found
        D.Err(Cyclic(_, _)) =>
            return true
        _ =>
            return false

test "both logics are reflexive, monotone and transitive on samples" =
    expect laws_hold()

test "search agrees with the checker of each logic" =
    expect search_agrees()

test "search decides the sample judgments" =
    expect decided()
    expect verdicts_exclusive()

test "what search proves is satisfied in every set model" =
    expect sound_in_set_models()

test "Peirce's law is satisfied in set models and has no proof" =
    expect peirce_separates()

test "a type the model does not size has no value" =
    expect unsized()

test "Curry checks the bare S combinator and Church refuses it" =
    expect disciplines() == (true, false)

test "elaboration gives a Church term whose erasure is the input" =
    expect elaboration_roundtrip()

test "erasure carries Church proofs to Curry proofs" =
    expect erasure_preserves() == (true, 5)

test "elaboration carries Curry proofs to Church proofs" =
    expect elaboration_preserves()

test "self-application is refused by elaboration" =
    expect self_application_refused()

```

## Package references

- Church, A. (1940). A formulation of the simple theory of types. *Journal of Symbolic Logic*, 5(2), 56–68. [doi:10.2307/2266170](https://doi.org/10.2307/2266170)
  Cited in [`lambda_calculus`](lambda_calculus.qvr.md).
- Dyckhoff, R. (1992). Contraction-free sequent calculi for intuitionistic logic. *Journal of Symbolic Logic*, 57(3), 795–807. [doi:10.2307/2275431](https://doi.org/10.2307/2275431)
  Cited in [`lambda_calculus.inhabitation`](lambda_calculus/inhabitation.qvr.md).
- Robinson, J. A. (1965). A machine-oriented logic based on the resolution principle. *Journal of the ACM*, 12(1), 23–41. [doi:10.1145/321250.321253](https://doi.org/10.1145/321250.321253)
  Cited in [`lambda_calculus.unification`](lambda_calculus/unification.qvr.md).
- Tait, W. W. (1967). Intensional interpretations of functionals of finite type I. *Journal of Symbolic Logic*, 32(2), 198–212. [doi:10.2307/2271658](https://doi.org/10.2307/2271658)
  Cited in [`lambda_calculus.reduction`](lambda_calculus/reduction.qvr.md).
