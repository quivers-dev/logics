---
title: Classical first-order logic with equality
description: Interpret scoped terms and formulas over finite first-order structures.
---

A finite structure gives a nonempty domain, an interpretation of each function and predicate, and the identity relation on domain elements. The quantifiers range over that domain. A ground term can denote an element, and an open term can be evaluated relative to an assignment. The syntax records binding, so the same representation can be used with the generated renaming and substitution operations.

```qvr
import classical_logic.connectives as C
import logic.models as M
import std.data as D

export syntax FirstOrder
    sorts
        Term : object
        Arguments : object
        Formula : object
        Name : data
    constructors
        NoArguments : -> Arguments
        Argument : Term, Arguments -> Arguments
        Function : Name, Arguments -> Term
        Predicate : Name, Arguments -> Formula
        Equal : Term, Term -> Formula
        Truth : -> Formula
        Falsity : -> Formula
        Negate : Formula -> Formula
        Conjoin : Formula, Formula -> Formula
        Disjoin : Formula, Formula -> Formula
        Implies : Formula, Formula -> Formula
        Exists : (x : Term).Formula -> Formula
        Forall : (x : Term).Formula -> Formula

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

`Interpret` accepts a module implementing `Structure`. The module determines the interpretations and their arities. Its `same` operation implements identity on the domain. `term` checks that every returned element belongs to the domain, and `evaluate` checks every quantifier instance. Undefined symbols and out-of-domain results give explicit errors. `satisfies` adapts this computation to `logic.models.Satisfaction`, which can also be used to evaluate entailment over a given class of structures.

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

    define term_in(m : Model, domain : Assignment, env : Assignment, t : FirstOrder.Term) : D.Result[EvaluationProblem, S.Element] !{} =
        case t motive => D.Result[EvaluationProblem, S.Element]
            FirstOrder.Term.var(i) =>
                let entry <- D.nth[S.Element](env, i)
                case entry
                    D.Some(element) =>
                        in_domain(m, domain, element)
                    D.None =>
                        return D.Err(UnboundVariable(i))
            Function(name, args) =>
                let values <- arguments(m, domain, env, args)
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

    define arguments(m : Model, domain : Assignment, env : Assignment, args : FirstOrder.Arguments) : D.Result[EvaluationProblem, Assignment] !{} =
        case args motive => D.Result[EvaluationProblem, Assignment]
            NoArguments =>
                return D.Ok(D.Nil)
            Argument(head, tail) =>
                let first <- term_in(m, domain, env, head)
                case first
                    D.Err(problem) =>
                        return D.Err(problem)
                    D.Ok(element) =>
                        let rest <- arguments(m, domain, env, tail)
                        case rest
                            D.Err(problem) =>
                                return D.Err(problem)
                            D.Ok(elements) =>
                                return D.Ok(D.Cons(element, elements))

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

    define quantify(m : Model, domain : Assignment, env : Assignment, body : Formula, universal : Bool) : Value !{} =
        D.fold_left[S.Element, Value](step, D.Ok(universal), domain)
    where
        define step(found : Value, element : S.Element) : Value !{} =
            case found
                D.Err(problem) =>
                    return D.Err(problem)
                D.Ok(aggregate) =>
                    let next <- formula_in(m, domain, D.Cons(element, env), body)
                    case next
                        D.Err(problem) =>
                            return D.Err(problem)
                        D.Ok(answer) =>
                            if universal then
                                return D.Ok(aggregate && answer)
                            else
                                return D.Ok(aggregate || answer)

    define formula_in(m : Model, domain : Assignment, env : Assignment, a : Formula) : Value !{} =
        case a motive => Value
            Truth =>
                let truth <- C.truth()
                return D.Ok(truth)
            Falsity =>
                let truth <- C.falsity()
                return D.Ok(truth)
            Predicate(name, args) =>
                let values <- arguments(m, domain, env, args)
                case values
                    D.Err(problem) =>
                        return D.Err(problem)
                    D.Ok(elements) =>
                        let truth <- S.predicate(m, name, elements)
                        D.option_to_result[EvaluationProblem, Bool](UndefinedPredicate(name), truth)
            Equal(left, right) =>
                equal_in(m, domain, env, left, right)
            Negate(body) =>
                let child <- formula_in(m, domain, env, body)
                case child
                    D.Err(problem) =>
                        return D.Err(problem)
                    D.Ok(answer) =>
                        let negated <- C.negate(answer)
                        return D.Ok(negated)
            Conjoin(left, right) =>
                binary(m, domain, env, left, right, C.both)
            Disjoin(left, right) =>
                binary(m, domain, env, left, right, C.either)
            Implies(left, right) =>
                binary(m, domain, env, left, right, C.implies)
            Exists(body) =>
                quantify(m, domain, env, body, false)
            Forall(body) =>
                quantify(m, domain, env, body, true)
    where
        define binary(model : Model, elements : Assignment, assignment : Assignment, left : Formula, right : Formula, operation : Bool * Bool -> Bool !{}) : Value !{} =
            let left_truth <- formula_in(model, elements, assignment, left)
            let right_truth <- formula_in(model, elements, assignment, right)
            combine(left_truth, right_truth, operation)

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
```
