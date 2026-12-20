# Semantic consequence in two classical languages

The same model-class interface returns a countermodel for a propositional judgment and for a quantified judgment in a class of finite structures.

```qvr
import classical_logic.propositional as P
import classical_logic.first_order as F
import logic.models as M
import std.data as D

module Unassigned : M.ModelClass
    export family Model : Type = P.Valuation
    export define members() : D.List[Model] !{} =
        return D.Cons(D.Nil, D.Nil)

module Propositional = M.Consequence(P.BooleanModels, Unassigned)

module Structures : F.Structure
    export family Model : Type = Bool
    export family Element : Type = Unit
    export define domain(m : Model) : D.List[Element] !{} =
        return D.Cons(unit, D.Nil)
    export define same(m : Model, a : Element, b : Element) : Bool !{} =
        return true
    export define function(m : Model, name : String, arguments : D.List[Element]) : D.Option[Element] !{} =
        return D.None
    export define predicate(m : Model, name : String, arguments : D.List[Element]) : D.Option[Bool] !{} =
        case arguments
            D.Cons(_, D.Nil) =>
                if name == "p" then
                    return D.Some(m)
                else
                    return D.None
            _ =>
                return D.None

module Values = F.Interpret(Structures)

module TwoStructures : M.ModelClass
    export family Model : Type = Bool
    export define members() : D.List[Model] !{} =
        return D.Cons(true, D.Cons(false, D.Nil))

module FirstOrder = M.Consequence(Values, TwoStructures)

define propositional_countermodel() : Bool !{} =
    let a : P.Propositional.Formula = P.Atom("p")
    let verdict <- Propositional.entails(D.Nil, a)
    Propositional.refuted(verdict)

define finite_countermodel() : Bool !{} =
    let x : F.FirstOrder.Term = F.FirstOrder.Term.var(0)
    let a : F.FirstOrder.Formula = F.Forall(F.Predicate("p", F.Argument(x, F.NoArguments)))
    let verdict <- FirstOrder.entails(D.Nil, a)
    case verdict motive => Bool
        M.Countermodel(m) =>
            return not m
        _ =>
            return false

test "the classical propositional evaluator composes with model-class consequence" =
    expect propositional_countermodel()

test "the finite first-order evaluator composes with model-class consequence" =
    expect finite_countermodel()
```
