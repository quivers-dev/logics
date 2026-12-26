---
title: Classical first-order logic with equality
description: The syntax of first-order terms, formulas, and natural deductions, and the evaluation of terms and formulas over finite first-order structures.
---

A first-order formula with equality is true or false only relative to a structure, and its truth can be computed when the structure is finite. This module evaluates terms and formulas in a finite structure that the caller supplies. A structure consists of a nonempty domain, an interpretation of each function symbol as an operation on the domain and an interpretation of each predicate symbol as a relation on it. The quantifiers range over the domain, and the equality symbol is interpreted as identity of domain elements. A closed term denotes an element of the domain, and a term or formula with free variables has a value relative to an assignment of elements to those variables.

The block below defines the syntax `FirstOrder`, the signature `Structure` that a caller implements, and the type `EvaluationProblem` of evaluation failures. A term is a variable or `Function(name, arguments)`, where a constant is a function symbol with `NoArguments`. `Exists` and `Forall` each bind one term variable in their body. Variables are de Bruijn indices ([de Bruijn, 1972](https://doi.org/10.1016/1385-7258%2872%2990034-0)), counted here from zero where de Bruijn counts from one: `FirstOrder.Term.var(i)` refers to the binder $i$ positions out from its occurrence, and an index past the enclosing quantifiers is free. Since the syntax records binding, Quivers generates its equality, shifting, occurrence, and substitution operations, and these respect the binders.

The sort `Derivation` holds the natural deductions that [`classical_logic.first_order.proofs`](first_order/proofs.qvr.md) checks, with one constructor for each rule. A rule that discharges an assumption binds it, as `Implication(A, h. P)` binds the assumption `h` of $A$ in `P`. `Hypothesis(i)` is entry $i$ of a list of assumptions, where `Index` is an integer that no binder renames, and `Opened(A)` is the name that the checker gives an assumption it opens. `FirstOrderNotation` writes formulas with the usual connectives, and a client opens it to write a derivation as a quotation with named binders.

An implementation of `Structure` gives a type of models and a type of elements. `domain(m)` lists the domain of `m`, and `same(m, a, b)` decides identity of two of its elements. `function` and `predicate` interpret a symbol at a list of arguments and return `None` where the symbol is undefined. An implementation fixes the arity of a symbol by returning `None` at lists of any other length. The module relies on two properties that it does not check: `same` is the identity relation on the domain, and the interpretations do not distinguish elements that `same` identifies.

```qvr
import classical_logic.connectives as C
import logic.models as M
import std.data as D

export syntax FirstOrder
    sorts
        Term : object
        Arguments : object
        Formula : object
        Derivation : object
        Name : data
        Index : data [type=Int]
    constructors
        NoArguments : Arguments
        Argument : Term, Arguments -> Arguments
        Function : Name, Arguments -> Term
        Predicate : Name, Arguments -> Formula
        Equal : Term, Term -> Formula
        Truth : Formula
        Falsity : Formula
        Negate : Formula -> Formula
        Conjoin : Formula, Formula -> Formula
        Disjoin : Formula, Formula -> Formula
        Implies : Formula, Formula -> Formula
        Exists : (x : Term).Formula -> Formula
        Forall : (x : Term).Formula -> Formula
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

deriving (Fold) for FirstOrder.Term
deriving (Fold) for FirstOrder.Formula
deriving (Fold) for FirstOrder.Derivation

#! Infix and binder notation for formulas, which quotations of derivations read.
export notation FirstOrderNotation for FirstOrder
    forall : "∀" x ". " A => Forall(x. A)
    exists : "∃" x ". " A => Exists(x. A)
    implies : A " → " B [assoc=right] => Implies(A, B)
    disjoin : A " ∨ " B [assoc=left] => Disjoin(A, B)
    conjoin : A " ∧ " B [assoc=left] => Conjoin(A, B)
    negate : "¬" A => Negate(A)
    equal : S " = " T => Equal(S, T)
    truth : "⊤" => Truth
    falsity : "⊥" => Falsity
    equal > negate
    negate > conjoin
    conjoin > disjoin
    disjoin > implies
    implies > forall
    forall = exists

#! A family of finite structures with its own domain element type.
export signature Structure
    family Model : Type
    family Element : Type
    define domain(m : Model) : D.List[Element] !{}
    define same(m : Model, a : Element, b : Element) : Bool !{}
    define function(m : Model, name : String, args : D.List[Element]) : D.Option[Element] !{}
    define predicate(m : Model, name : String, args : D.List[Element]) : D.Option[Bool] !{}

export family EvaluationProblem : Type
    constructor EmptyDomain : EvaluationProblem
    constructor UnboundVariable : Int -> EvaluationProblem
    constructor UndefinedFunction : String -> EvaluationProblem
    constructor UndefinedPredicate : String -> EvaluationProblem
    constructor OutsideDomain : EvaluationProblem
```

## Evaluation in a structure

The functor `Interpret`, defined in the block below, takes an implementation `S` of `Structure` and exports the evaluators `term`, `evaluate`, `value`, and `satisfies`, all with the empty effect row. An assignment is a list of elements whose entry $i$ is the value of the variable with index $i$, and a quantifier evaluates its body once for each element of the domain with that element added at the head. `term(m, env, t)` returns the denotation of `t`, `evaluate(m, env, formula)` returns the truth value of `formula`, and `value(m, formula)` is `evaluate` at the empty assignment, which is the case of a closed formula. A value has type `D.Result[EvaluationProblem, Bool]`.

An evaluation fails with one of five problems. `EmptyDomain` is returned before anything else when `domain(m)` is empty. `UnboundVariable(i)` is returned when the assignment has no entry $i$, and `UndefinedFunction(name)` and `UndefinedPredicate(name)` when `S` returns `None`. `OutsideDomain` is returned when an entry of the assignment or the result of a function is not `same` as any listed element. Evaluation does not stop early: both sides of a binary connective are evaluated, as is every instance of a quantifier, and a problem in any of them is the result for the whole formula.

`Interpret(S)` has the components of `logic.models.Satisfaction`, so it can be passed to `logic.models.Consequence` together with a class of structures. `satisfies(m, premises, conclusion)` returns `NoValue` when a premise or the conclusion has an evaluation problem in `m`, `Unsatisfied` when every premise is true and the conclusion false, and `Satisfied` otherwise. A countermodel in the class refutes first-order entailment, but the absence of one does not establish it.

```qvr
export module Interpret(S : Structure)
    export family Formula : Type = FirstOrder.Formula
    export family Context : Type = D.List[Formula]
    export family Model : Type = S.Model
    export family Value : Type = D.Result[EvaluationProblem, Bool]
    family Assignment : Type = D.List[S.Element]

    export define same_formula(a : Formula, b : Formula) : Bool !{} =
        FirstOrder.Formula.eq(a, b)

    define in_domain(m : Model, domain : Assignment, element : S.Element) : D.Result[EvaluationProblem, S.Element] !{} =
        let found <- D.member[S.Element](same, element, domain)
        if found then
            return D.Ok(element)
        else
            return D.Err(OutsideDomain)
    where
        define same(a : S.Element, b : S.Element) : Bool !{} =
            S.same(m, a, b)

    # An argument list stops at its first undefined term. Folding to
    # functions lets us decide when to evaluate the tail of the list.
    family ElementAt : Type = Model * Assignment * Assignment -> D.Result[EvaluationProblem, S.Element] !{}
    family ArgumentsAt : Type = Model * Assignment * Assignment -> D.Result[EvaluationProblem, Assignment] !{}

    define variable_at(i : Int) : ElementAt !{} =
        return at
    where
        define at(m : Model, domain : Assignment, env : Assignment) : D.Result[EvaluationProblem, S.Element] !{} =
            let entry <- D.nth[S.Element](env, i)
            case entry
                D.Some(element) =>
                    in_domain(m, domain, element)
                D.None =>
                    return D.Err(UnboundVariable(i))

    define function_at(name : String, args : ArgumentsAt) : ElementAt !{} =
        return at
    where
        define at(m : Model, domain : Assignment, env : Assignment) : D.Result[EvaluationProblem, S.Element] !{} =
            let values <- args(m, domain, env)
            case values
                D.Err(problem) =>
                    return D.Err(problem)
                D.Ok(elements) =>
                    let denotation <- S.function(m, name, elements)
                    case denotation
                        D.None =>
                            return D.Err(UndefinedFunction(name))
                        D.Some(element) =>
                            in_domain(m, domain, element)

    define empty_at() : ArgumentsAt !{} =
        return at
    where
        define at(m : Model, domain : Assignment, env : Assignment) : D.Result[EvaluationProblem, Assignment] !{} =
            return D.Ok(D.Nil)

    define argument_at(head : ElementAt, tail : ArgumentsAt) : ArgumentsAt !{} =
        return at
    where
        define at(m : Model, domain : Assignment, env : Assignment) : D.Result[EvaluationProblem, Assignment] !{} =
            let first <- head(m, domain, env)
            case first
                D.Err(problem) =>
                    return D.Err(problem)
                D.Ok(element) =>
                    let rest <- tail(m, domain, env)
                    case rest
                        D.Err(problem) =>
                            return D.Err(problem)
                        D.Ok(elements) =>
                            return D.Ok(D.Cons(element, elements))

    define term_in(m : Model, domain : Assignment, env : Assignment, t : FirstOrder.Term) : D.Result[EvaluationProblem, S.Element] !{} =
        let at <- FirstOrder.Term.fold[ElementAt, ArgumentsAt](function_at, variable_at, empty_at, argument_at, t)
        at(m, domain, env)

    define arguments(m : Model, domain : Assignment, env : Assignment, args : FirstOrder.Arguments) : D.Result[EvaluationProblem, Assignment] !{} =
        let at <- FirstOrder.Arguments.fold[ElementAt, ArgumentsAt](function_at, variable_at, empty_at, argument_at, args)
        at(m, domain, env)

    define equal_in(m : Model, domain : Assignment, env : Assignment, a : FirstOrder.Term, b : FirstOrder.Term) : Value !{} =
        let left <- term_in(m, domain, env, a)
        case left
            D.Err(problem) =>
                return D.Err(problem)
            D.Ok(x) =>
                let right <- term_in(m, domain, env, b)
                case right
                    D.Err(problem) =>
                        return D.Err(problem)
                    D.Ok(y) =>
                        let same <- S.same(m, x, y)
                        return D.Ok(same)

    define combine(a : Value, b : Value, operation : Bool * Bool -> Bool !{}) : Value !{} =
        case (a, b)
            (D.Err(problem), _) =>
                return D.Err(problem)
            (_, D.Err(problem)) =>
                return D.Err(problem)
            (D.Ok(x), D.Ok(y)) =>
                let answer <- operation(x, y)
                return D.Ok(answer)

    # A formula as its value under each assignment to its free variables.
    family Meaning : Type = Assignment -> Value !{}

    define formula_in(m : Model, domain : Assignment, env : Assignment, a : Formula) : Value !{} =
        let meaning <- FirstOrder.Formula.fold[Meaning](predicate, equal, truth, falsity, negation, conjunction, disjunction, implication, existential, universal, a)
        meaning(env)
    where
        define constant(value : Bool) : Meaning !{} =
            return at
        where
            define at(g : Assignment) : Value !{} =
                return D.Ok(value)
        define truth() : Meaning !{} =
            let value <- C.truth()
            constant(value)
        define falsity() : Meaning !{} =
            let value <- C.falsity()
            constant(value)
        define predicate(name : String, args : FirstOrder.Arguments) : Meaning !{} =
            return at
        where
            define at(g : Assignment) : Value !{} =
                let values <- arguments(m, domain, g, args)
                case values
                    D.Err(problem) =>
                        return D.Err(problem)
                    D.Ok(elements) =>
                        let found <- S.predicate(m, name, elements)
                        D.option_to_result[EvaluationProblem, Bool](UndefinedPredicate(name), found)
        define equal(left : FirstOrder.Term, right : FirstOrder.Term) : Meaning !{} =
            return at
        where
            define at(g : Assignment) : Value !{} =
                equal_in(m, domain, g, left, right)
        define negation(body : Meaning) : Meaning !{} =
            return at
        where
            define at(g : Assignment) : Value !{} =
                let child <- body(g)
                case child
                    D.Err(problem) =>
                        return D.Err(problem)
                    D.Ok(answer) =>
                        let negated <- C.negate(answer)
                        return D.Ok(negated)
        define connective(left : Meaning, right : Meaning, operation : Bool * Bool -> Bool !{}) : Meaning !{} =
            return at
        where
            define at(g : Assignment) : Value !{} =
                let left_truth <- left(g)
                let right_truth <- right(g)
                combine(left_truth, right_truth, operation)
        define conjunction(left : Meaning, right : Meaning) : Meaning !{} =
            connective(left, right, C.both)
        define disjunction(left : Meaning, right : Meaning) : Meaning !{} =
            connective(left, right, C.either)
        define implication(left : Meaning, right : Meaning) : Meaning !{} =
            connective(left, right, C.implies)
        define quantifier(body : Meaning, every : Bool) : Meaning !{} =
            return at
        where
            define at(g : Assignment) : Value !{} =
                D.fold_left[S.Element, Value](step, D.Ok(every), domain)
            where
                define step(found : Value, element : S.Element) : Value !{} =
                    case found
                        D.Err(problem) =>
                            return D.Err(problem)
                        D.Ok(aggregate) =>
                            let next <- body(D.Cons(element, g))
                            case next
                                D.Err(problem) =>
                                    return D.Err(problem)
                                D.Ok(answer) =>
                                    if every then
                                        return D.Ok(aggregate && answer)
                                    else
                                        return D.Ok(aggregate || answer)
        define existential(body : Meaning) : Meaning !{} =
            quantifier(body, false)
        define universal(body : Meaning) : Meaning !{} =
            quantifier(body, true)

    export define term(m : Model, env : D.List[S.Element], value : FirstOrder.Term) : D.Result[EvaluationProblem, S.Element] !{} =
        let domain <- S.domain(m)
        case domain
            D.Nil =>
                return D.Err(EmptyDomain)
            D.Cons(_, _) =>
                term_in(m, domain, env, value)

    export define evaluate(m : Model, env : D.List[S.Element], formula : Formula) : Value !{} =
        let domain <- S.domain(m)
        case domain
            D.Nil =>
                return D.Err(EmptyDomain)
            D.Cons(_, _) =>
                formula_in(m, domain, env, formula)

    export define value(m : Model, formula : Formula) : Value !{} =
        evaluate(m, D.Nil, formula)

    export define satisfies(m : Model, premises : Context, conclusion : Formula) : M.Status !{} =
        let logical_premises <- D.fold_left[Formula, Value](step, D.Ok(true), premises)
        let logical_conclusion <- value(m, conclusion)
        let answer <- combine(logical_premises, logical_conclusion, C.implies)
        case answer
            D.Err(_) =>
                return M.NoValue
            D.Ok(true) =>
                return M.Satisfied
            D.Ok(false) =>
                return M.Unsatisfied
    where
        define step(found : Value, formula : Formula) : Value !{} =
            let next <- value(m, formula)
            combine(found, next, C.both)
```

## Tests

The tests below use the structure `Booleans`, whose domain is the two truth values, with one constant `truth` denoting true and one unary predicate `true` that holds of true alone. The first test evaluates $\forall x\, \exists y\, x = y$, in which the outer variable has index 1 under the inner quantifier. The second evaluates $\forall x\, (x = \mathit{truth} \to \mathit{true}(x))$, which combines a constant, equality, and a predicate. The third checks that a variable evaluated at the empty assignment gives `UnboundVariable(0)`.

```qvr
module Booleans : Structure
    export family Model : Type = Unit
    export family Element : Type = Bool
    export define domain(m : Unit) : D.List[Bool] !{} =
        return D.Cons(true, D.Cons(false, D.Nil))
    export define same(m : Unit, x : Bool, y : Bool) : Bool !{} =
        return x == y
    export define function(m : Unit, name : String, args : D.List[Bool]) : D.Option[Bool] !{} =
        case args
            D.Nil =>
                if name == "truth" then
                    return D.Some(true)
                else
                    return D.None
            _ =>
                return D.None
    export define predicate(m : Unit, name : String, args : D.List[Bool]) : D.Option[Bool] !{} =
        case args
            D.Cons(head, D.Nil) =>
                if name == "true" then
                    return D.Some(head)
                else
                    return D.None
            _ =>
                return D.None

module Check = Interpret(Booleans)

define quantified_equality() : Bool !{} =
    let formula : FirstOrder.Formula = Forall(Exists(Equal(FirstOrder.Term.var(1), FirstOrder.Term.var(0))))
    let result <- Check.value(unit, formula)
    case result
        D.Ok(truth) =>
            return truth
        _ =>
            return false

define quantified_predicate() : Bool !{} =
    let term : FirstOrder.Term = Function("truth", NoArguments)
    let formula : FirstOrder.Formula = Forall(Implies(Equal(FirstOrder.Term.var(0), term), Predicate("true", Argument(FirstOrder.Term.var(0), NoArguments))))
    let result <- Check.value(unit, formula)
    case result
        D.Ok(truth) =>
            return truth
        _ =>
            return false

define unbound_term() : Bool !{} =
    let result <- Check.term(unit, D.Nil, FirstOrder.Term.var(0))
    case result
        D.Err(UnboundVariable(0)) =>
            return true
        _ =>
            return false

test "nested quantifiers retain the outer variable" =
    expect quantified_equality()

test "a constant and a predicate share the same finite domain" =
    expect quantified_predicate()

test "an unbound term has no denotation" =
    expect unbound_term()

# Each connective at arguments that tell it from its converse and from the other connectives,
# each quantifier at a body true of one element only, and satisfaction at premises that hold or
# fail and at a conclusion that has no value.
define connective_values() : D.List[D.Result[EvaluationProblem, Bool]] !{} =
    let t = Function("truth", NoArguments)
    let on_true = Predicate("true", Argument(FirstOrder.Term.var(0), NoArguments))
    let formulas = D.Cons(Truth, D.Cons(Falsity, D.Cons(Negate(Truth), D.Cons(Conjoin(Truth, Falsity), D.Cons(Conjoin(Truth, Truth), D.Cons(Disjoin(Falsity, Truth), D.Cons(Disjoin(Falsity, Falsity), D.Cons(Implies(Falsity, Truth), D.Cons(Implies(Truth, Falsity), D.Cons(Exists(on_true), D.Cons(Forall(on_true), D.Cons(Equal(t, t), D.Nil))))))))))))
    D.List.map[FirstOrder.Formula, D.Result[EvaluationProblem, Bool]](at_unit, formulas)
where
    define at_unit(a : FirstOrder.Formula) : D.Result[EvaluationProblem, Bool] !{} =
        Check.value(unit, a)

define satisfaction() : D.List[M.Status] !{} =
    let missing = Predicate("missing", NoArguments)
    let a <- Check.satisfies(unit, D.Cons(Truth, D.Nil), Falsity)
    let b <- Check.satisfies(unit, D.Cons(Falsity, D.Nil), Truth)
    let c <- Check.satisfies(unit, D.Cons(Truth, D.Cons(Falsity, D.Nil)), Falsity)
    let d <- Check.satisfies(unit, D.Nil, Truth)
    let e <- Check.satisfies(unit, D.Cons(Truth, D.Nil), missing)
    return D.Cons(a, D.Cons(b, D.Cons(c, D.Cons(d, D.Cons(e, D.Nil)))))

test "each connective and quantifier has its truth table" =
    expect connective_values() == D.Cons(D.Ok(true), D.Cons(D.Ok(false), D.Cons(D.Ok(false), D.Cons(D.Ok(false), D.Cons(D.Ok(true), D.Cons(D.Ok(true), D.Cons(D.Ok(false), D.Cons(D.Ok(true), D.Cons(D.Ok(false), D.Cons(D.Ok(true), D.Cons(D.Ok(false), D.Cons(D.Ok(true), D.Nil))))))))))))

test "satisfaction implies the conclusion by the conjunction of the premises" =
    expect satisfaction() == D.Cons(M.Unsatisfied, D.Cons(M.Satisfied, D.Cons(M.Satisfied, D.Cons(M.Satisfied, D.Cons(M.NoValue, D.Nil)))))
```

## References

- de Bruijn, N. G. (1972). Lambda calculus notation with nameless dummies, a tool for automatic formula manipulation, with application to the Church-Rosser theorem. *Indagationes Mathematicae (Proceedings)*, 75(5), 381–392. [doi:10.1016/1385-7258(72)90034-0](https://doi.org/10.1016/1385-7258%2872%2990034-0)
