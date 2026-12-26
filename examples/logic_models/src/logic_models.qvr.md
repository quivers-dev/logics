# Semantic consequence in two classical languages

Two languages whose models are of different kinds should be able to share one interface for classes of models. `logic.models.Consequence` takes an implementation of `Satisfaction` and a finite `ModelClass` over the same type of models, and it builds the consequence relation that holds when no member of the class is a countermodel. This client applies it to the two evaluators of `classical_logic`: [`classical_logic.propositional`](../../../packages/classical_logic/src/classical_logic/propositional.qvr.md), whose models are valuations, and [`classical_logic.first_order`](../../../packages/classical_logic/src/classical_logic/first_order.qvr.md), whose models are finite structures.

The block below sets up two classes of valuations and one class of structures, and it tests the judgment of one formula over each.

For the propositional case, the class `FalseLetter` has a single member, the valuation that makes $p$ false. The judgment $\vDash p$ thus has a countermodel in the class, and the first test expects the verdict to be refuted. The class `Unassigned` also has a single member, the empty valuation, which gives no letter a value. The second test expects the verdict `Unvalued(m)` for $\vDash p$ over that class, with `m` the empty valuation, so the class neither refutes nor establishes the judgment.

For the first-order case, `Structures` implements `Structure` with a Boolean as the model. Each model has a one-element domain, on which identity holds trivially, no function symbols, and one unary predicate `p` that holds of the element exactly when the model is `true`. The class `TwoStructures` lists both models. The judgment $\vDash \forall x\, p(x)$ fails in the model `false`, and the third test expects the verdict `Countermodel(m)` with `m` equal to `false`.

Both verdicts are relative to the listed class. A countermodel in a class refutes the classical judgment, as it does in the first and third tests. A verdict of `Valid` over `FalseLetter` or `TwoStructures` would not establish the judgment classically, since `FalseLetter` omits the other valuations of the letters and `TwoStructures` omits every structure with a larger domain.

```qvr
import classical_logic.propositional as P
import classical_logic.first_order as F
import logic.models as M
import std.data as D

# One valuation, which makes the letter p false.
module FalseLetter : M.ModelClass
    export family Model : Type = P.Valuation
    export define members() : D.List[Model] !{} =
        return D.Cons(D.Cons(("p", false), D.Nil), D.Nil)

module Propositional = M.Consequence(P.BooleanModels, FalseLetter)

# One valuation, the empty one, which gives no letter a value.
module Unassigned : M.ModelClass
    export family Model : Type = P.Valuation
    export define members() : D.List[Model] !{} =
        return D.Cons(D.Nil, D.Nil)

module Unvalued = M.Consequence(P.BooleanModels, Unassigned)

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

# The empty valuation gives p no value, so the class neither refutes nor establishes p.
define propositional_unvalued() : Bool !{} =
    let a : P.Propositional.Formula = P.Atom("p")
    let verdict <- Unvalued.entails(D.Nil, a)
    case verdict motive => Bool
        M.Unvalued(m) =>
            case m
                D.Nil =>
                    return true
                D.Cons(_, _) =>
                    return false
        M.Valid =>
            return false
        M.Countermodel(_) =>
            return false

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

test "a valuation that does not list a letter leaves the judgment without a value" =
    expect propositional_unvalued()

test "the finite first-order evaluator composes with model-class consequence" =
    expect finite_countermodel()
```
