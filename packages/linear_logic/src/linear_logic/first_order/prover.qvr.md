---
title: "Proof search in first-order linear logic"
description: "A prover for MILL1 that searches for focused cut-free sequent proofs by unification, and MILL1 as a logic."
---

A judgment of MILL1 is settled by a proof of its goal from its hypotheses, or by the information that no proof exists. This module searches for a cut-free sequent proof of a judgment, and it finds the instances of the quantifiers by unification. It also presents MILL1 as a logic, whose proofs are the natural deductions that [`linear_logic.first_order.natural_deduction`](natural_deduction.qvr.md) checks. The prover and that checker share no code beyond the language of [`linear_logic`](../../linear_logic.qvr.md), and the tests below compare the two.

## Deciding provability

The prover searches backward from the goal for a cut-free sequent proof. Its rules for the axiom, the tensor, and the implication are

$$
\frac{}{P(\vec s) \vdash P(\vec t)}\ \vec s = \vec t \qquad
\frac{\Gamma \vdash A \quad \Delta \vdash B}{\Gamma, \Delta \vdash A \otimes B} \qquad
\frac{\Gamma, A, B \vdash C}{\Gamma, A \otimes B \vdash C} \qquad
\frac{\Gamma, A \vdash B}{\Gamma \vdash A \multimap B} \qquad
\frac{\Gamma \vdash A \quad \Delta, B \vdash C}{\Gamma, \Delta, A \multimap B \vdash C}
$$

and its rules for the quantifiers are

$$
\frac{\Gamma \vdash A[x := a]}{\Gamma \vdash \forall x.\, A}{}^{\ast} \qquad
\frac{\Gamma, A[x := t] \vdash C}{\Gamma, \forall x.\, A \vdash C} \qquad
\frac{\Gamma \vdash A[x := t]}{\Gamma \vdash \exists x.\, A} \qquad
\frac{\Gamma, A[x := a] \vdash C}{\Gamma, \exists x.\, A \vdash C}{}^{\ast},
$$

where the starred rules take a fresh eigenvariable $a$. The axiom applies only to atoms. A premise of each rule has fewer connectives and quantifiers than its conclusion.

The deduction `Prover` below states these rules as questions and answers. The item `need(N, G, C)` asks whether the context $G$ proves $C$ under $N$ eigenvariables, and the item `done(N, G, C)` answers that it does. While $C$ is an implication or a universal, only the right rule of $C$ applies. Every other $C$ makes the question `ready(N, G, C)`, at which either a right rule decomposes $C$ or one hypothesis $F$ is chosen for a left rule or the axiom. The item `left(N, F, G, C)` records that choice, with $G$ as the rest of the context, and the item `used(N, F, G, C)` answers it.

The left rules of the implication $A \multimap B$ and the universal keep the chosen hypothesis, in that they continue with `left` at the result $B$ and at the instance. The left rules of the tensor and the existential return the parts of the hypothesis to the context of a `ready` question. The axiom requires that $F$ is an atom equal to the goal and that no other hypothesis is left.

`Prover` thus restricts the calculus displayed above in two ways. It applies a left rule only when the goal is an atom, a tensor, or an existential, and after the left rule of an implication or a universal it continues with the hypothesis that the rule produces. Both restrictions belong to the discipline of focused proofs, which [Andreoli (1992)](https://doi.org/10.1093/logcom/2.3.297) introduced for linear logic ([Liang and Miller, 2009, §1.1](https://doi.org/10.1016/j.tcs.2009.07.041)): invertible rules apply first, and a chosen formula is then decomposed without interruption until an invertible rule applies to it. The rules for $\multimap$ on the right, $\otimes$ on the left, $\forall$ on the right, and $\exists$ on the left are the invertible ones. `Prover` imposes only part of the discipline, since it does not apply the two invertible left rules first, and since the right rules of the tensor and the existential ask an unrestricted question about each part of the goal.

A rule whose name ends in `open`, `first`, or `second` asks for a premise, and the rule with the same stem concludes from the answers.

The rules `tensor_right` and `implies_left` each have two premises, and the hypotheses of the conclusion are divided between the two. The rules that ask for these premises match the context of the question against `join(G, H)` up to the structural laws, and so they ask for both premises at every division of the context. Each of the two concluding rules requires its two answers at the same `G` and `H`. An occurrence of a hypothesis thus goes to one premise, and no division is left out.

The context is built by `join` from hypotheses `given(A)`, with `empty` for the empty context. The view `unordered` reads the association and exchange of the theory `LP` of [`substructural_logic.algebra`](../../../../substructural_logic/src/substructural_logic/algebra.qvr.md) at `join`, and `without_empty` reads the unit equations of `Unital`. A context is thus a multiset of hypotheses, and `join(G, H)` matches each of its divisions into two parts.

An eigenvariable is the variable `Logic.Term.var(N)`, and its rule moves to $N + 1$. The instance $t$ of the other two quantifier rules is not guessed. The rules `all_left_choose` and `exists_right_choose` conclude with a term `T` that no premise binds, and search leaves it open as a metavariable, which the axiom binds by unification ([Robinson, 1965](https://doi.org/10.1145/321250.321253)). The scope `T : Logic.Term[N]` admits only terms over the $N$ eigenvariables that exist when the term is chosen, which enforces the eigenvariable condition.

```qvr
import std.data as D
import logic as L
import linear_logic as M
import std.semiring
import substructural_logic.algebra as A
import linear_logic.first_order.natural_deduction (Proof, Hyp, Abstract, Apply, Pair, Unpack, Generalize, Specialize, Pack, Open, infer, check)
open M

object Domain : FinSet 1

#! A context is a multiset of hypotheses.
deduction signature Judgments
    atoms empty
    constructor given : Logic.Formula -> Item
    constructor join : Item, Item -> Item
    constructor need : Nat, Item, Logic.Formula -> Item
    constructor done : Nat, Item, Logic.Formula -> Item
    constructor ready : Nat, Item, Logic.Formula -> Item
    constructor left : Nat, Logic.Formula, Item, Logic.Formula -> Item
    constructor used : Nat, Logic.Formula, Item, Logic.Formula -> Item
    constructor choose_left : Nat, Logic.Formula, Logic.Term, Item, Logic.Formula -> Item
    constructor choose_right : Nat, Item, Logic.Formula, Logic.Term -> Item

view unordered : A.LP -> Judgments
    Structure => Item
    fork(x, y) => join(x, y)

view without_empty : A.Unital -> Judgments
    Structure => Item
    fork(x, y) => join(x, y)
    empty => empty

# The measure of an item is three times the number of connectives and quantifiers in its sequent,
# plus a term for its judgment: 2 for need, 1 for ready, 0 for left and choose_right, -1 for done
# and choose_left, and -2 for used. A formula instantiated at a term keeps its size. The check
# requires, at every size of a rule's variables, that
#
# 1. a rule that asks a question has one premise, a question of larger measure;
# 2. a rule that answers a question has a question as its first premise, and its other premises
#    are answers of smaller measure than its conclusion;
# 3. a structural law keeps the measure.
#
# The check does not prove that search ends. The text after the rules argues that from 1 to 3.
meta define descends(calculus : RuleSet) : RuleVerdict !{} =
    case calculus
        RuleSet(rs, laws, _) =>
            let verdict <- laws_keep(laws)
            case verdict
                RuleFails(_, _) =>
                    return verdict
                RulesHold =>
                    rules_descend(rs)

meta define laws_keep(laws : Seq[LawDesc]) : RuleVerdict !{} =
    case laws
        SeqNil =>
            return RulesHold
        SeqCons(LawDesc(name, _, variables, left, right), rest) =>
            let kept <- equal_at(SeqCons("", variables), left, right)
            if kept then
                laws_keep(rest)
            else
                return RuleFails(name, "the structural law changes the measure")

meta define equal_at(xs : Seq[String], left : RuleTerm, right : RuleTerm) : Bool !{} =
    case xs
        SeqNil =>
            return true
        SeqCons(x, rest) =>
            let (l, u) <- coefficient(x, left)
            let (r, v) <- coefficient(x, right)
            let others <- equal_at(rest, left, right)
            return l == r && u && v && others

meta define rules_descend(rs : Seq[RuleDesc]) : RuleVerdict !{} =
    case rs
        SeqNil =>
            return RulesHold
        SeqCons(RuleDesc(name, _, variables, SeqCons(first, others), conclusion, _, _), rest) =>
            let asked <- asks(first)
            let question <- asks(conclusion)
            if question then
                let smaller <- exceeds(variables, first, conclusion)
                let alone <- none_left(others)
                if asked && smaller && alone then
                    rules_descend(rest)
                else
                    return RuleFails(name, "a question must follow from one question of larger measure")
            else
                let settled <- smaller_answers(variables, others, conclusion)
                if asked && settled then
                    rules_descend(rest)
                else
                    return RuleFails(name, "an answer must follow from a question and answers of smaller measure")
        SeqCons(RuleDesc(name, _, _, SeqNil, _, _, _), _) =>
            return RuleFails(name, "the rule has no premise")

meta define asks(item : RuleTerm) : Bool !{} =
    case item
        RuleApply(name, _) =>
            return name == "need" || name == "ready" || name == "left" || name == "choose_left" || name == "choose_right"
        _ =>
            return false

meta define none_left(premises : Seq[RuleTerm]) : Bool !{} =
    case premises
        SeqNil =>
            return true
        SeqCons(_, _) =>
            return false

meta define smaller_answers(variables : Seq[SynBinder], premises : Seq[RuleTerm], conclusion : RuleTerm) : Bool !{} =
    case premises
        SeqNil =>
            let (_, known) <- coefficient("", conclusion)
            return known
        SeqCons(answer, rest) =>
            let question <- asks(answer)
            let smaller <- exceeds(variables, conclusion, answer)
            let others <- smaller_answers(variables, rest, conclusion)
            return (not question) && smaller && others

# Whether the measure of the first item is above that of the second at every size of the variables.
meta define exceeds(variables : Seq[SynBinder], larger : RuleTerm, smaller : RuleTerm) : Bool !{} =
    let (m, u) <- coefficient("", larger)
    let (n, v) <- coefficient("", smaller)
    let bounded <- bounded_at(variables, larger, smaller)
    return m > n && u && v && bounded

meta define bounded_at(xs : Seq[SynBinder], larger : RuleTerm, smaller : RuleTerm) : Bool !{} =
    case xs
        SeqNil =>
            return true
        SeqCons(BindIndex(x, _), rest) =>
            let (m, _) <- coefficient(x, larger)
            let (n, _) <- coefficient(x, smaller)
            let others <- bounded_at(rest, larger, smaller)
            return m >= n && others
        SeqCons(_, _) =>
            return false

# The coefficient of the size of a variable in the measure of a term, or the constant part for the
# empty name. The second component says whether the term is one that the measure is defined on.
meta define coefficient(x : String, term : RuleTerm) : Int * Bool !{} =
    case term
        RuleVariable(y, _) =>
            if x == y then
                return (1, true)
            else
                return (0, true)
        RuleApply("empty", SeqNil) =>
            return (0, true)
        RuleApply("given", SeqCons(a, SeqNil)) =>
            coefficient(x, a)
        RuleApply("join", SeqCons(a, SeqCons(b, SeqNil))) =>
            summed(x, 0, a, b)
        RuleData(_, "Pred", _) =>
            return (0, true)
        RuleData(_, "Tensor", SeqCons(a, SeqCons(b, SeqNil))) =>
            summed(x, 1, a, b)
        RuleData(_, "Implies", SeqCons(a, SeqCons(b, SeqNil))) =>
            summed(x, 1, a, b)
        RuleData(_, "All", SeqCons(a, SeqNil)) =>
            enlarged(x, a)
        RuleData(_, "Exists", SeqCons(a, SeqNil)) =>
            enlarged(x, a)
        RuleApply("need", SeqCons(_, SeqCons(g, SeqCons(c, SeqNil)))) =>
            judged(x, 2, g, c)
        RuleApply("ready", SeqCons(_, SeqCons(g, SeqCons(c, SeqNil)))) =>
            judged(x, 1, g, c)
        RuleApply("done", SeqCons(_, SeqCons(g, SeqCons(c, SeqNil)))) =>
            judged(x, 0 - 1, g, c)
        RuleApply("choose_right", SeqCons(_, SeqCons(g, SeqCons(c, SeqCons(_, SeqNil))))) =>
            judged(x, 0, g, c)
        RuleApply("left", SeqCons(_, SeqCons(f, SeqCons(g, SeqCons(c, SeqNil))))) =>
            focused(x, 0, f, g, c)
        RuleApply("used", SeqCons(_, SeqCons(f, SeqCons(g, SeqCons(c, SeqNil))))) =>
            focused(x, 0 - 2, f, g, c)
        RuleApply("choose_left", SeqCons(_, SeqCons(f, SeqCons(_, SeqCons(g, SeqCons(c, SeqNil)))))) =>
            focused(x, 0 - 1, f, g, c)
        _ =>
            return (0, false)

meta define summed(x : String, connectives : Int, a : RuleTerm, b : RuleTerm) : Int * Bool !{} =
    let (l, u) <- coefficient(x, a)
    let (r, v) <- coefficient(x, b)
    if x == "" then
        return (l + r + connectives, u && v)
    else
        return (l + r, u && v)

meta define enlarged(x : String, a : RuleTerm) : Int * Bool !{} =
    let (n, u) <- coefficient(x, a)
    if x == "" then
        return (n + 1, u)
    else
        return (n, u)

meta define judged(x : String, phase : Int, g : RuleTerm, c : RuleTerm) : Int * Bool !{} =
    let (n, u) <- summed(x, 0, g, c)
    if x == "" then
        return (3 * n + phase, u)
    else
        return (3 * n, u)

meta define focused(x : String, phase : Int, f : RuleTerm, g : RuleTerm, c : RuleTerm) : Int * Bool !{} =
    let (m, u) <- judged(x, phase, g, c)
    let (n, v) <- coefficient(x, f)
    return (m + 3 * n, u && v)

#! A focused cut-free sequent calculus for MILL1 with atomic axioms.
export deduction Prover[W = std.semiring.Boolean] : Domain -> Domain
    extends Judgments, unordered, without_empty
    static assert descends(rules)
    rule implies_right_open : need(N, G, Implies(A, B)) |- need(N, join(given(A), G), B)
    rule implies_right : need(N, G, Implies(A, B)), done(N, join(given(A), G), B) |- done(N, G, Implies(A, B))
    rule all_right_open : need(N, G, All(x. A[x])) |- need(N + 1, G, A[Logic.Term.var(N)])
    rule all_right : need(N, G, All(x. A[x])), done(N + 1, G, A[Logic.Term.var(N)]) |- done(N, G, All(x. A[x]))
    rule ready_atom : need(N, G, Pred(P, S)) |- ready(N, G, Pred(P, S))
    rule ready_tensor : need(N, G, Tensor(A, B)) |- ready(N, G, Tensor(A, B))
    rule ready_exists : need(N, G, Exists(x. A[x])) |- ready(N, G, Exists(x. A[x]))
    rule tensor_right_first : ready(N, join(G, H), Tensor(A, B)) |- need(N, G, A)
    rule tensor_right_second : ready(N, join(G, H), Tensor(A, B)) |- need(N, H, B)
    rule tensor_right : ready(N, join(G, H), Tensor(A, B)), done(N, G, A), done(N, H, B) |- done(N, join(G, H), Tensor(A, B))
    rule exists_right_choose[T : Logic.Term[N]] : ready(N, G, Exists(x. A[x])) |- choose_right(N, G, Exists(x. A[x]), T)
    rule exists_right_open : choose_right(N, G, Exists(x. A[x]), T) |- need(N, G, A[T])
    rule exists_right : choose_right(N, G, Exists(x. A[x]), T), done(N, G, A[T]) |- done(N, G, Exists(x. A[x]))
    rule focus_open : ready(N, join(given(F), G), C) |- left(N, F, G, C)
    rule focus : ready(N, join(given(F), G), C), used(N, F, G, C) |- done(N, join(given(F), G), C)
    rule axiom : left(N, Pred(P, S), empty, Pred(P, S)) |- used(N, Pred(P, S), empty, Pred(P, S))
    rule tensor_left_open : left(N, Tensor(A, B), G, C) |- ready(N, join(given(A), join(given(B), G)), C)
    rule tensor_left : left(N, Tensor(A, B), G, C), done(N, join(given(A), join(given(B), G)), C) |- used(N, Tensor(A, B), G, C)
    rule implies_left_second : left(N, Implies(A, B), join(G, H), C) |- left(N, B, H, C)
    rule implies_left_first : left(N, Implies(A, B), join(G, H), C) |- need(N, G, A)
    rule implies_left : left(N, Implies(A, B), join(G, H), C), done(N, G, A), used(N, B, H, C) |- used(N, Implies(A, B), join(G, H), C)
    rule all_left_choose[T : Logic.Term[N]] : left(N, All(x. A[x]), G, C) |- choose_left(N, All(x. A[x]), T, G, C)
    rule all_left_open : choose_left(N, All(x. A[x]), T, G, C) |- left(N, A[T], G, C)
    rule all_left : choose_left(N, All(x. A[x]), T, G, C), used(N, A[T], G, C) |- used(N, All(x. A[x]), G, C)
    rule exists_left_open : left(N, Exists(x. A[x]), G, C) |- ready(N + 1, join(given(A[Logic.Term.var(N)]), G), C)
    rule exists_left : left(N, Exists(x. A[x]), G, C), done(N + 1, join(given(A[Logic.Term.var(N)]), G), C) |- used(N, Exists(x. A[x]), G, C)
```

`Prover.Certificate.search` returns a certificate of `done(0, G, C)` when the closure of the question `need(0, G, C)` contains that answer, and `Refuted` when the closure is complete without it.

The static assertion `descends` checks two conditions at every rule. Both are stated in a measure that counts connectives and quantifiers and orders the kinds of item. First, a rule that asks a question has exactly one premise, which is a question of larger measure. Second, a rule that answers has a question as its first premise, and its other premises are answers of smaller measure than its conclusion. The structural laws keep the measure.

From these two conditions we argue that the closure is finite. The argument is given here in prose, and the module does not prove it. By the first condition, the questions below `need(0, G, C)` form a tree whose depth is bounded by the measure of that question. The tree branches finitely up to the names of metavariables, since a context has finitely many divisions and a rule applies to an item with finitely many most general unifiers. By the second condition and induction on the measure, each question then has finitely many answers.

If the argument is correct, `decide` thus returns `Undecided` only when search meets its item limit or its work limit before the closure is complete.

That `Refuted` means that no proof exists depends on two facts about MILL1, which this module assumes and does not prove: the rules of `Prover` are complete for the calculus displayed above, and a most general unifier stands for every instance. Completeness is a theorem for focused proofs in linear logic with one-sided sequents, which [Liang and Miller (2009, §2, Theorem 1)](https://doi.org/10.1016/j.tcs.2009.07.041) state and credit to Andreoli (1992). [Chaudhuri, Pfenning, and Price (2006, §2, Theorem 2)](https://doi.org/10.1007/11814771_9) state it for a focused calculus of first-order intuitionistic linear logic, whose connectives include the four of MILL1. This module does not derive the completeness of `Prover` from either theorem. Its tests compare the prover with the checker on the judgments of the section [The checker and the prover agree](#the-checker-and-the-prover-agree), and with a search that lacks the restrictions of `Prover` on the small sequents of the [last section](#focused-and-unfocused-search).

## The logic

`prove(premises, conclusion)` returns the result of search on a judgment, and `proves(premises, proof, conclusion)` holds when the certificate `proof` replays as a proof of the judgment. `decide(premises, conclusion)` runs search on a judgment of closed formulas. It returns `Provable` if search returns a certificate, `Unprovable` if the closure is complete without a proof, `Undecided` if search returns neither, as it does when it stops at its item or work limit, and `Unscoped` if some formula of the judgment is not closed.

`MILL1` presents the result as a logic in the sense of the [`logic`](../../../../logic/README.md) package. Its contexts are lists of hypotheses, its verdict is the `Decision`, and its proofs are natural deductions, which `check` checks with no parameters. A verdict holds when it is `Provable` and is refuted when it is `Unprovable`, so that an `Unscoped` or `Undecided` judgment neither holds nor is refuted. `FormulaEquality` compares formulas up to the names of bound variables.

```qvr
#! The verdict of search.
export family Decision : Type deriving (Eq, Show)
    constructor Provable : Decision
    constructor Unprovable : Decision
    constructor Undecided : Decision
    constructor Unscoped : Decision

define all_closed(xs : D.List[Logic.Formula]) : Bool !{} =
    D.all[Logic.Formula](closed, xs)
where
    define closed(a : Logic.Formula) : Bool !{} =
        scoped(a, 0)

define antecedent(xs : D.List[Logic.Formula]) : Prover.Item !{} =
    D.List.fold[Logic.Formula, Prover.Item](none, more, xs)
where
    define none() : Prover.Item !{} =
        return Prover.empty
    define more(a : Logic.Formula, rest : Prover.Item) : Prover.Item !{} =
        return Prover.join(Prover.given(a), rest)

#! A cut-free proof of a judgment of closed formulas, or why search returned none.
export define prove(premises : D.List[Logic.Formula], conclusion : Logic.Formula) : Prover.WitnessResult !{} =
    let g <- antecedent(premises)
    let facts = Prover.weighted_cons(Prover.need(0, g, conclusion), true, Prover.weighted_nil)
    Prover.Certificate.search(facts, Prover.done(0, g, conclusion), 10000, 1000000, Prover.SearchOrder.Earliest)

#! Whether a certificate is a cut-free proof of a judgment.
export define proves(premises : D.List[Logic.Formula], proof : Prover.Certificate, conclusion : Logic.Formula) : Bool !{} =
    let g <- antecedent(premises)
    let facts = Prover.weighted_cons(Prover.need(0, g, conclusion), true, Prover.weighted_nil)
    let replayed <- Prover.Certificate.check(facts, Prover.done(0, g, conclusion), proof)
    case replayed
        Prover.WitnessResult.Valid =>
            return true
        _ =>
            return false

#! Decide a judgment of closed formulas.
export define decide(premises : D.List[Logic.Formula], conclusion : Logic.Formula) : Decision !{} =
    let closed <- all_closed(D.Cons(conclusion, premises))
    if closed then
        let found <- prove(premises, conclusion)
        case found
            Prover.WitnessResult.Proved(_) =>
                return Provable
            Prover.WitnessResult.Refuted =>
                return Unprovable
            _ =>
                return Undecided
    else
        return Unscoped

family LinearFormula : Type = Logic.Formula
family NaturalDeduction : Type = Proof

define certified(xs : D.List[Logic.Formula], p : Proof, goal : Logic.Formula) : Bool !{} =
    check(xs, p, goal, 0)

#! Formulas up to the names of bound variables.
export module FormulaEquality : L.Equality
    export family Formula : Type = LinearFormula
    export define same_formula(a : Logic.Formula, b : Logic.Formula) : Bool !{} =
        Logic.Formula.eq(a, b)

#! MILL1 over closed formulas.
export module MILL1
    module Lists = L.ListContexts(FormulaEquality)
    export family Formula : Type = LinearFormula
    export family Context : Type = D.List[Logic.Formula]
    export family Verdict : Type = Decision
    export family Proof : Type = NaturalDeduction

    export define same_formula(a : Logic.Formula, b : Logic.Formula) : Bool !{} =
        Logic.Formula.eq(a, b)

    export define entails(premises : D.List[Logic.Formula], conclusion : Logic.Formula) : Decision !{} =
        decide(premises, conclusion)

    export define holds(v : Decision) : Bool !{} =
        return v == Provable

    export define refuted(v : Decision) : Bool !{} =
        return v == Unprovable

    export define check(premises : D.List[Logic.Formula], p : Proof, conclusion : Logic.Formula) : Bool !{} =
        certified(premises, p, conclusion)

    export define single(a : Logic.Formula) : D.List[Logic.Formula] !{} =
        Lists.single(a)

    export define weakenings(g : D.List[Logic.Formula], a : Logic.Formula) : D.List[D.List[Logic.Formula]] !{} =
        Lists.weakenings(g, a)

    export define cuts(outer : D.List[Logic.Formula], a : Logic.Formula, inner : D.List[Logic.Formula]) : D.List[D.List[Logic.Formula]] !{} =
        Lists.cuts(outer, a, inner)
```

## Order of quantification

$\exists x.\, \forall y.\, f(x, y) \vdash \forall y.\, \exists x.\, f(x, y)$ holds and its converse does not. The test below checks four things. The checker accepts a proof of the first judgment. It rejects one candidate proof of the converse (stated with the argument places of $f$ exchanged), which instantiates the universal at a constant and then tries to generalize over that constant. The prover finds the first judgment provable and the converse unprovable. Only the last of these bears on whether the converse has any proof, and it does so insofar as search is complete.

```qvr
define atom(name : String) : Logic.Formula !{} =
    return Pred(name, End)

define index(i : Int) : Logic.Term !{} =
    return Logic.Term.var(i)

define refused(xs : D.List[Logic.Formula], p : Proof, parameters : Int) : Bool !{} =
    let found <- infer(xs, p, parameters)
    case found
        D.Some(_) =>
            return false
        D.None =>
            return true

define fixed() : Logic.Formula !{} =
    let x <- index(0)
    let y <- index(1)
    let f <- span("f", y, x)
    return Exists(All(f))

define varying() : Logic.Formula !{} =
    let x <- index(0)
    let y <- index(1)
    let f <- span("f", x, y)
    return All(Exists(f))

define quantifier_order() : Bool * Bool * Bool * Bool !{} =
    let x <- index(0)
    let y <- index(1)
    let z <- index(2)
    let a <- fixed()
    let b <- varying()
    let f_xz <- span("f", x, z)
    let f_xy <- span("f", x, y)
    let tied <- span("f", y, x)
    let body = Pack(f_xz, x, Specialize(Hyp(0), y))
    let forward = Generalize(Open(Hyp(0), body))
    let c <- constant("a")
    let reverse = Open(Specialize(Hyp(0), c), Pack(All(f_xy), x, Generalize(Hyp(0))))
    let one <- check(D.Cons(a, D.Nil), forward, b, 0)
    let two <- refused(D.Cons(All(Exists(tied)), D.Nil), reverse, 0)
    let three <- decide(D.Cons(a, D.Nil), b)
    let four <- decide(D.Cons(b, D.Nil), a)
    return (one, two, three == Provable, four == Unprovable)

test "a uniform witness can be used after universal introduction" =
    expect quantifier_order() == (true, true, true, true)
```

## The checker and the prover agree

The first test below runs the prover on six judgments. It finds $a \otimes b \vdash b \otimes a$ and $\exists x.\, p(x),\ \forall x.\, (p(x) \multimap q) \vdash q$ provable, both of which have a natural deduction that the checker accepts in the tests of [`linear_logic.first_order.natural_deduction`](natural_deduction.qvr.md), and it finds $\vdash \forall x.\, (p(x) \multimap p(x))$ provable. It finds unprovable the three judgments that linearity forbids, $a, a \vdash a$, $a \vdash a \otimes a$, and $a \vdash b \multimap a$. A judgment with an open formula is `Unscoped`.

The second test runs both procedures on the same eight judgments, each given with its hypotheses, a natural deduction, and a goal. It requires `check` to accept every deduction and `decide` to return `Provable` for its judgment.

The third test instantiates the law checkers of `logic`. On three sample formulas MILL1 is reflexive, it is not monotone, since $a \vdash a$ holds and its weakening by $b$ is refuted, and it admits the one sampled cut. Since `MILL1` is passed to these checkers, the compiler checks it against the law `exclusive` of `Verdicts` at each of the four verdicts, and so none both holds and is refuted.

The fourth test concerns certificates. For two judgments it requires that `prove` return a certificate, that `proves` accept the certificate for its own judgment, and that `proves` refuse it for each of the other judgments it is offered for. A certificate of $a \otimes b \vdash b \otimes a$ must be refused for $a \otimes b \vdash a \otimes b$ and for $a, b \vdash b \otimes a$, and a certificate of $\exists x.\, p(x),\ \forall x.\, (p(x) \multimap q) \vdash q$ must be refused for $\forall x.\, (p(x) \multimap q) \vdash q$.

The fifth test runs `decide` on nine judgments that differ in the occurrences, instances, and witnesses they need. It finds $(a \otimes b) \multimap c \vdash b \multimap (a \multimap c)$ and $a \multimap (b \multimap c) \vdash (b \otimes a) \multimap c$ provable, as well as $\exists x.\, (p(x) \multimap q),\ \forall x.\, p(x) \vdash q$, in which the universal is instantiated at the eigenvariable of the existential. It finds $q$ provable from $\forall x.\, (p(x) \multimap (p(x) \multimap q))$ with two occurrences of $\forall x.\, p(x)$ and unprovable with one.

From $\forall x.\, f(x, x)$ the test finds $\exists y.\, \exists x.\, f(x, y)$ provable and $\exists y.\, \forall x.\, f(x, y)$ unprovable. It also finds $\exists x.\, p(x) \vdash \forall x.\, p(x)$ and $\vdash \exists x.\, (p(x) \multimap \forall y.\, p(y))$ unprovable.

The last test concerns three hypotheses that chain through a function symbol $s$, namely $\forall x.\, (p(x) \multimap q(s(x)))$, $\forall x.\, (q(s(s(x))) \multimap p(x))$, and $\forall x.\, q(s(x))$. An answer about $q$ at one term then answers a question about $q$ at another. The test expects `decide` to find $\exists x.\, q(x)$ provable from the three, and unprovable from each of three contexts that have one hypothesis more than a proof of the goal can use.

```qvr
module Laws = L.Laws(MILL1, MILL1)

define agreement() : Bool * Bool * Bool * Bool * Bool * Bool !{} =
    let a <- atom("a")
    let b <- atom("b")
    let x <- index(0)
    let p = Pred("p", Arg(x, End))
    let q <- atom("q")
    let one <- decide(D.Cons(Tensor(a, b), D.Nil), Tensor(b, a))
    let two <- decide(D.Cons(Exists(p), D.Cons(All(Implies(p, q)), D.Nil)), q)
    let three <- decide(D.Nil, All(Implies(p, p)))
    let four <- decide(D.Cons(a, D.Cons(a, D.Nil)), a)
    let five <- decide(D.Cons(a, D.Nil), Tensor(a, a))
    let six <- decide(D.Cons(a, D.Nil), Implies(b, a))
    return (one == Provable, two == Provable, three == Provable, four == Unprovable, five == Unprovable, six == Unprovable)

define open_judgment() : Bool !{} =
    let x <- index(0)
    let p = Pred("p", Arg(x, End))
    let v <- decide(D.Nil, p)
    return v == Unscoped

define laws() : Bool * Bool * Bool !{} =
    let a <- atom("a")
    let b <- atom("b")
    let samples = D.Cons(a, D.Cons(Tensor(a, b), D.Cons(Implies(a, b), D.Nil)))
    let reflexive <- Laws.reflexivity(samples)
    let r <- L.clean[Logic.Formula](reflexive)
    let monotone <- Laws.monotonicity(D.Cons((D.Cons(a, D.Nil), a), D.Nil), D.Cons(b, D.Nil))
    let m <- fails(monotone)
    let cut = D.Cons((D.Cons(a, D.Cons(b, D.Nil)), Tensor(a, b), D.Cons(Tensor(a, b), D.Nil), Tensor(b, a)), D.Nil)
    let transitive <- Laws.transitivity(cut)
    let t <- L.clean[D.List[Logic.Formula] * Logic.Formula](transitive)
    return (r, m, t)

define fails(found : L.Finding[D.List[Logic.Formula] * Logic.Formula]) : Bool !{} =
    case found
        L.Fails(_) =>
            return true
        _ =>
            return false

# Each case is a judgment of closed formulas with a deduction of it; both the
# checker and search must accept it.
define checked_and_provable(cases : D.List[D.List[Logic.Formula] * Proof * Logic.Formula]) : Bool !{} =
    case cases
        D.Nil =>
            return true
        D.Cons((xs, p, goal), rest) =>
            let accepted <- check(xs, p, goal, 0)
            let verdict <- decide(xs, goal)
            if accepted && verdict == Provable then
                checked_and_provable(rest)
            else
                return false

define deductions() : D.List[D.List[Logic.Formula] * Proof * Logic.Formula] !{} =
    let a <- atom("a")
    let b <- atom("b")
    let q <- atom("q")
    let x <- index(0)
    let p = Pred("p", Arg(x, End))
    let s = Pred("s", Arg(x, End))
    let sx = Fun("successor", Arg(x, End))
    let successor = Pred("s", Arg(sx, End))
    let y <- index(1)
    let z <- index(2)
    let witness = Open(Hyp(0), Apply(Specialize(Hyp(2), x), Hyp(0)))
    let f_xz <- span("f", x, z)
    let order = Generalize(Open(Hyp(0), Pack(f_xz, x, Specialize(Hyp(0), y))))
    let fixed_order <- fixed()
    let varying_order <- varying()
    let one = (D.Cons(a, D.Cons(a, D.Nil)), Pair(Hyp(0), Hyp(1)), Tensor(a, a))
    let two = (D.Cons(Tensor(a, b), D.Nil), Unpack(Hyp(0), Pair(Hyp(1), Hyp(0))), Tensor(b, a))
    let three = (D.Cons(a, D.Nil), Apply(Abstract(a, Hyp(0)), Hyp(0)), a)
    let four = (D.Cons(Exists(p), D.Cons(All(Implies(p, q)), D.Nil)), witness, q)
    let five = (D.Cons(Exists(p), D.Nil), Open(Hyp(0), Pack(p, x, Hyp(0))), Exists(p))
    let six = (D.Cons(fixed_order, D.Nil), order, varying_order)
    let seven = (D.Cons(All(s), D.Nil), Generalize(Specialize(Hyp(0), sx)), All(successor))
    let eight = ((D.Nil : D.List[Logic.Formula]), Generalize(Abstract(p, Hyp(0))), All(Implies(p, p)))
    return D.Cons(one, D.Cons(two, D.Cons(three, D.Cons(four, D.Cons(five, D.Cons(six, D.Cons(seven, D.Cons(eight, D.Nil))))))))

test "the prover proves what the checker accepts and refuses what linearity forbids" =
    expect agreement() == (true, true, true, true, true, true)
    expect open_judgment()

define every_deduction_provable() : Bool !{} =
    let cases <- deductions()
    checked_and_provable(cases)

test "every judgment with a checked deduction is provable" =
    expect every_deduction_provable()

test "MILL1 is reflexive and transitive on its samples and not monotone" =
    expect laws() == (true, true, true)

# Whether search returns a certificate of the first judgment that replays for it, and whether the
# same certificate is refused for the second judgment.
define separates(xs : D.List[Logic.Formula], goal : Logic.Formula, ys : D.List[Logic.Formula], other : Logic.Formula) : Bool !{} =
    let found <- prove(xs, goal)
    case found
        Prover.WitnessResult.Proved(proof) =>
            let accepted <- proves(xs, proof, goal)
            let transferred <- proves(ys, proof, other)
            return accepted && (not transferred)
        _ =>
            return false

test "a certificate of search proves its own judgment and no other" =
    let a = atom("a")
    let b = atom("b")
    let p = Pred("p", Arg(index(0), End))
    let q = atom("q")
    let ab = D.Cons(Tensor(a, b), (D.Nil : D.List[Logic.Formula]))
    let some = D.Cons(Exists(p), D.Cons(All(Implies(p, q)), (D.Nil : D.List[Logic.Formula])))
    expect separates(ab, Tensor(b, a), ab, Tensor(a, b))
    expect separates(ab, Tensor(b, a), D.Cons(a, D.Cons(b, D.Nil)), Tensor(b, a))
    expect separates(some, q, D.Cons(All(Implies(p, q)), D.Nil), q)

test "the prover distinguishes witnesses, instances and occurrences" =
    let a = atom("a")
    let b = atom("b")
    let c = atom("c")
    let q = atom("q")
    let p = Pred("p", Arg(index(0), End))
    let f_xx = span("f", index(0), index(0))
    let f_xy = span("f", index(0), index(1))
    let twice = All(Implies(p, Implies(p, q)))
    expect decide(D.Cons(Implies(Tensor(a, b), c), D.Nil), Implies(b, Implies(a, c))) == Provable
    expect decide(D.Cons(Implies(a, Implies(b, c)), D.Nil), Implies(Tensor(b, a), c)) == Provable
    expect decide(D.Cons(Exists(Implies(p, q)), D.Cons(All(p), D.Nil)), q) == Provable
    expect decide(D.Cons(All(p), D.Cons(All(p), D.Cons(twice, D.Nil))), q) == Provable
    expect decide(D.Cons(All(p), D.Cons(twice, D.Nil)), q) == Unprovable
    expect decide(D.Cons(Exists(p), D.Nil), All(p)) == Unprovable
    expect decide(D.Cons(All(f_xx), D.Nil), Exists(Exists(f_xy))) == Provable
    expect decide(D.Cons(All(f_xx), D.Nil), Exists(All(f_xy))) == Unprovable
    expect decide(D.Nil, Exists(Implies(p, All(p)))) == Unprovable

# Universals over a function symbol s that chain: q(s y) from p(y), p(y) from q(s (s y)), and
# q(s y) outright. An answer about q at one term answers a question about q at another. Each
# unprovable judgment has one hypothesis more than a proof of its goal can use.
test "search ends on hypotheses that chain through a function symbol" =
    let x = index(0)
    let sx = Fun("s", Arg(x, End))
    let q_sx = Pred("q", Arg(sx, End))
    let first = All(Implies(Pred("p", Arg(x, End)), q_sx))
    let second = All(Implies(Pred("q", Arg(Fun("s", Arg(sx, End)), End)), Pred("p", Arg(x, End))))
    let last = All(q_sx)
    let goal = Exists(Pred("q", Arg(x, End)))
    let chain = D.Cons(first, D.Cons(second, D.Cons(last, (D.Nil : D.List[Logic.Formula]))))
    expect decide(chain, goal) == Provable
    expect decide(D.Cons(last, chain), goal) == Unprovable
    expect decide(D.Cons(first, D.Cons(last, D.Cons(last, (D.Nil : D.List[Logic.Formula])))), goal) == Unprovable
    expect decide(D.Cons(second, chain), goal) == Unprovable
```

## Focused and unfocused search

Since this module assumes the completeness of `Prover` and does not prove it, we compare the prover with a search that lacks its restrictions. The deduction `Unfocused` below states the rules displayed [above](#deciding-provability) without the two restrictions of `Prover`. The property after it compares the two deductions on every sequent with at most two hypotheses and at most two connectives and quantifiers whose atoms apply one predicate to a constant or to a bound variable. It expects `decide` to reach a verdict on each of these sequents, and it expects that verdict to be the one that unfocused search reaches.

```qvr
# The rules of the cut-free calculus, each applicable at any time.
deduction Unfocused[W = std.semiring.Boolean] : Domain -> Domain
    extends Judgments, unordered, without_empty
    rule axiom : need(N, given(Pred(P, S)), Pred(P, S)) |- done(N, given(Pred(P, S)), Pred(P, S))
    rule tensor_right_first : need(N, join(G, H), Tensor(A, B)) |- need(N, G, A)
    rule tensor_right_second : need(N, join(G, H), Tensor(A, B)) |- need(N, H, B)
    rule tensor_right : need(N, join(G, H), Tensor(A, B)), done(N, G, A), done(N, H, B) |- done(N, join(G, H), Tensor(A, B))
    rule tensor_left_open : need(N, join(given(Tensor(A, B)), G), C) |- need(N, join(given(A), join(given(B), G)), C)
    rule tensor_left : need(N, join(given(Tensor(A, B)), G), C), done(N, join(given(A), join(given(B), G)), C) |- done(N, join(given(Tensor(A, B)), G), C)
    rule implies_right_open : need(N, G, Implies(A, B)) |- need(N, join(given(A), G), B)
    rule implies_right : need(N, G, Implies(A, B)), done(N, join(given(A), G), B) |- done(N, G, Implies(A, B))
    rule implies_left_first : need(N, join(given(Implies(A, B)), join(G, H)), C) |- need(N, G, A)
    rule implies_left_second : need(N, join(given(Implies(A, B)), join(G, H)), C) |- need(N, join(given(B), H), C)
    rule implies_left : need(N, join(given(Implies(A, B)), join(G, H)), C), done(N, G, A), done(N, join(given(B), H), C) |- done(N, join(given(Implies(A, B)), join(G, H)), C)
    rule all_right_open : need(N, G, All(x. A[x])) |- need(N + 1, G, A[Logic.Term.var(N)])
    rule all_right : need(N, G, All(x. A[x])), done(N + 1, G, A[Logic.Term.var(N)]) |- done(N, G, All(x. A[x]))
    rule all_left_choose[T : Logic.Term[N]] : need(N, join(given(All(x. A[x])), G), C) |- choose_left(N, All(x. A[x]), T, G, C)
    rule all_left_open : choose_left(N, All(x. A[x]), T, G, C) |- need(N, join(given(A[T]), G), C)
    rule all_left : choose_left(N, All(x. A[x]), T, G, C), done(N, join(given(A[T]), G), C) |- done(N, join(given(All(x. A[x])), G), C)
    rule exists_right_choose[T : Logic.Term[N]] : need(N, G, Exists(x. A[x])) |- choose_right(N, G, Exists(x. A[x]), T)
    rule exists_right_open : choose_right(N, G, Exists(x. A[x]), T) |- need(N, G, A[T])
    rule exists_right : choose_right(N, G, Exists(x. A[x]), T), done(N, G, A[T]) |- done(N, G, Exists(x. A[x]))
    rule exists_left_open : need(N, join(given(Exists(x. A[x])), G), C) |- need(N + 1, join(given(A[Logic.Term.var(N)]), G), C)
    rule exists_left : need(N, join(given(Exists(x. A[x])), G), C), done(N + 1, join(given(A[Logic.Term.var(N)]), G), C) |- done(N, join(given(Exists(x. A[x])), G), C)

define unfocused(premises : D.List[Logic.Formula], conclusion : Logic.Formula) : Decision !{} =
    let g <- D.List.fold[Logic.Formula, Unfocused.Item](none, more, premises)
    let facts = Unfocused.weighted_cons(Unfocused.need(0, g, conclusion), true, Unfocused.weighted_nil)
    let found <- Unfocused.Certificate.search(facts, Unfocused.done(0, g, conclusion), 10000, 1000000, Unfocused.SearchOrder.Earliest)
    case found
        Unfocused.WitnessResult.Proved(_) =>
            return Provable
        Unfocused.WitnessResult.Refuted =>
            return Unprovable
        _ =>
            return Undecided
where
    define none() : Unfocused.Item !{} =
        return Unfocused.empty
    define more(a : Logic.Formula, rest : Unfocused.Item) : Unfocused.Item !{} =
        return Unfocused.join(Unfocused.given(a), rest)

family Binary : Type deriving (Eq, Show)
    constructor Tensors : Binary
    constructor Implications : Binary

family Quantifier : Type deriving (Eq, Show)
    constructor Universal : Quantifier
    constructor Existential : Quantifier

# The argument of an atom: the variable of the nearest quantifier, that of the next one, or the
# constant k.
family Near : Type deriving (Eq, Show)
    constructor Nearest : Near
    constructor Constant : Near

family Far : Type deriving (Eq, Show)
    constructor Within : Near -> Far
    constructor Next : Far

# The formulas with one connective or quantifier, and those with two.
family One : Type deriving (Eq, Show)
    constructor Joined : Binary -> One
    constructor Bound : Quantifier, Near -> One

family Two : Type deriving (Eq, Show)
    constructor JoinedLeft : Binary, One -> Two
    constructor JoinedRight : Binary, One -> Two
    constructor BoundJoined : Quantifier, Binary, Near, Near -> Two
    constructor BoundTwice : Quantifier, Quantifier, Far -> Two

# The sequents, by the places of their connectives. The other hypotheses are copies of the atom p(k).
family Small : Type deriving (Eq, Show)
    constructor Atomic : Copies -> Small
    constructor GoalOne : Copies, One -> Small
    constructor GoalTwo : Copies, Two -> Small
    constructor HypothesisOne : Bool, One -> Small
    constructor HypothesisTwo : Bool, Two -> Small
    constructor OneEach : Bool, One, One -> Small
    constructor OneTwice : One, One -> Small

family Copies : Type deriving (Eq, Show)
    constructor Zero : Copies
    constructor Single : Copies
    constructor Double : Copies

define joined(b : Binary, x : Logic.Formula, y : Logic.Formula) : Logic.Formula !{} =
    case b
        Tensors =>
            return Tensor(x, y)
        Implications =>
            return Implies(x, y)

define bound(q : Quantifier, body : Logic.Formula) : Logic.Formula !{} =
    case q
        Universal =>
            return All(body)
        Existential =>
            return Exists(body)

define near(t : Near) : Logic.Formula !{} =
    case t
        Nearest =>
            return Pred("p", Arg(Logic.Term.var(0), End))
        Constant =>
            return Pred("p", Arg(Fun("k", End), End))

define far(t : Far) : Logic.Formula !{} =
    case t
        Within(u) =>
            near(u)
        Next =>
            return Pred("p", Arg(Logic.Term.var(1), End))

define with_one(a : One) : Logic.Formula !{} =
    let k <- near(Constant)
    case a
        Joined(b) =>
            joined(b, k, k)
        Bound(q, t) =>
            let body <- near(t)
            bound(q, body)

define with_two(a : Two) : Logic.Formula !{} =
    let k <- near(Constant)
    case a
        JoinedLeft(b, x) =>
            let y <- with_one(x)
            joined(b, y, k)
        JoinedRight(b, x) =>
            let y <- with_one(x)
            joined(b, k, y)
        BoundJoined(q, b, t, u) =>
            let x <- near(t)
            let y <- near(u)
            let body <- joined(b, x, y)
            bound(q, body)
        BoundTwice(q, r, t) =>
            let body <- far(t)
            let inner <- bound(r, body)
            bound(q, inner)

define copies(n : Copies) : D.List[Logic.Formula] !{} =
    let k <- near(Constant)
    case n
        Zero =>
            return D.Nil
        Single =>
            return D.Cons(k, D.Nil)
        Double =>
            return D.Cons(k, D.Cons(k, D.Nil))

define optional(more : Bool) : D.List[Logic.Formula] !{} =
    if more then
        copies(Single)
    else
        return D.Nil

define sequent(s : Small) : D.List[Logic.Formula] * Logic.Formula !{} =
    let k <- near(Constant)
    case s
        Atomic(n) =>
            let xs <- copies(n)
            return (xs, k)
        GoalOne(n, a) =>
            let xs <- copies(n)
            let c <- with_one(a)
            return (xs, c)
        GoalTwo(n, a) =>
            let xs <- copies(n)
            let c <- with_two(a)
            return (xs, c)
        HypothesisOne(more, a) =>
            let xs <- optional(more)
            let h <- with_one(a)
            return (D.Cons(h, xs), k)
        HypothesisTwo(more, a) =>
            let xs <- optional(more)
            let h <- with_two(a)
            return (D.Cons(h, xs), k)
        OneEach(more, a, b) =>
            let xs <- optional(more)
            let h <- with_one(a)
            let c <- with_one(b)
            return (D.Cons(h, xs), c)
        OneTwice(a, b) =>
            let h <- with_one(a)
            let i <- with_one(b)
            return (D.Cons(h, D.Cons(i, D.Nil)), k)

# The verdict of the focused search and that of the unfocused one.
define verdicts(s : Small) : Decision * Decision !{} =
    let (premises, conclusion) <- sequent(s)
    let one <- decide(premises, conclusion)
    let two <- unfocused(premises, conclusion)
    return (one, two)

property "focused and unfocused search give one verdict on every small sequent" forall (s : Small) =
    let both = verdicts(s)
    expect both[0] == both[1]
    expect both[0] != Undecided
```

## References

- Andreoli, J.-M. (1992). Logic programming with focusing proofs in linear logic. *Journal of Logic and Computation*, 2(3), 297–347. [doi:10.1093/logcom/2.3.297](https://doi.org/10.1093/logcom/2.3.297)
- Chaudhuri, K., Pfenning, F., & Price, G. (2006). A logical characterization of forward and backward chaining in the inverse method. In U. Furbach & N. Shankar (Eds.), *Automated Reasoning: Third International Joint Conference, IJCAR 2006* (Lecture Notes in Computer Science, Vol. 4130, pp. 97–111). Springer. [doi:10.1007/11814771_9](https://doi.org/10.1007/11814771_9)
- Liang, C., & Miller, D. (2009). Focusing and polarization in linear, intuitionistic, and classical logics. *Theoretical Computer Science*, 410(46), 4747–4768. [doi:10.1016/j.tcs.2009.07.041](https://doi.org/10.1016/j.tcs.2009.07.041)
- Robinson, J. A. (1965). A machine-oriented logic based on the resolution principle. *Journal of the ACM*, 12(1), 23–41. [doi:10.1145/321250.321253](https://doi.org/10.1145/321250.321253)
