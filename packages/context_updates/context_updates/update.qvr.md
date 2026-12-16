# Typed context updates

A context update takes a state and returns a value with a successor
state. The input and output can have different types. For instance,
introducing a referent or opening a question can add a field to the
state that a subsequent update can read. The result type keeps the
value and the state in separate fields even if either is a product.

Two updates compose when the first update's successor type agrees with
the second update's input type. The continuation can use both the first
value and its successor state. The same composition works for a finite
world model or for a state that contains a law or a grammar-specific
record.

```qvr
#! A returned value and the state that would be available to the next update.
export family Outcome[Value : Type, State : Type] : Type
    constructor Updated : Value * State -> Outcome[Value, State]

#! A transition from one typed state to another with a returned value.
export family Update[Before : Type, After : Type, Value : Type] : Type = Before -> Outcome[Value, After] !{}

#! Interpret the result of an update while retaining its successor state.
export define map_value[Before : Type, After : Type, A : Type, B : Type](
    step : Update[Before, After, A], read : A -> B !{},
) : Update[Before, After, B] !{} =
    return state -> run(state)
where
    define run(state : Before) : Outcome[B, After] !{} =
        let first <- step(state)
        let Updated(value, after) = first
        let interpreted <- read(value)
        return Updated(interpreted, after)

#! Choose the next update using the first value and run it on the successor state.
export define then_with[Before : Type, Middle : Type, After : Type, A : Type, B : Type](
    first : Update[Before, Middle, A], next : A -> Update[Middle, After, B] !{},
) : Update[Before, After, B] !{} =
    return state -> run(state)
where
    define run(state : Before) : Outcome[B, After] !{} =
        let result <- first(state)
        let Updated(value, middle) = result
        let continuation <- next(value)
        continuation(middle)
```

A grammar may introduce a name into the state, and an interpretation can
consult it in the next update. Here the first transition introduces a
referent into a typed context. The continuation compares the referent
with the name it was given and records whether they agree.

```qvr
family Empty : Type
    constructor EmptyContext : Empty

family WithReferent : Type
    constructor Referent : String -> WithReferent

family Checked : Type
    constructor CheckedReferent : String * Bool -> Checked

define add_referent(context : Empty) : Outcome[String, WithReferent] !{} =
    return Updated("Ada", Referent("Ada"))

define read_referent(expected : String) : Update[WithReferent, Checked, Bool] !{} =
    return context -> identify(context)
where
    define identify(context : WithReferent) : Outcome[Bool, Checked] !{} =
        let Referent(name) = context
        let same = name == expected
        return Updated(same, CheckedReferent(name, same))

define sample() : Bool !{} =
    let result <- then_with[Empty, WithReferent, Checked, String, Bool](add_referent, read_referent)
    let after <- result(EmptyContext)
    let Updated(resolved, CheckedReferent(_, retained)) = after
    return resolved && retained
```

```qvr example
expect sample() == true
```
