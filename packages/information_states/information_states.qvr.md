# Information states

An issue specifies which states resolve it. Its state can be a set of
possible worlds, a discourse record, or another domain of information.
Each issue has one explicit state type. Conjunction and disjunction of
issues keep that type and evaluate the same state in both components.

A finite state represents the worlds that remain open. It supports a
proposition exactly when every world it leaves open belongs to the
proposition. The same test works with any finite world model and
supports the empty state in accordance with set inclusion.

```qvr
#! The predicate of states that resolve an issue.
export family Issue[State : Type] : Type = State -> Bool !{}

#! An issue resolved when both of its parts are resolved.
export define both[State : Type](left : Issue[State], right : Issue[State]) : Issue[State] !{} =
    return state -> resolved(state)
where
    define resolved(state : State) : Bool !{} =
        let l <- left(state)
        let r <- right(state)
        return l && r

#! An issue resolved when either of its parts is resolved.
export define either[State : Type](left : Issue[State], right : Issue[State]) : Issue[State] !{} =
    return state -> resolved(state)
where
    define resolved(state : State) : Bool !{} =
        let l <- left(state)
        let r <- right(state)
        return l || r

#! A finite set of worlds, used as a proposition or an information state.
export family WorldSet[n : Nat] : Type = Bool[Fin n]

#! The issue defined by support for one proposition.
export define support[n : Nat](proposition : WorldSet[n]) : Issue[WorldSet[n]] !{} =
    return state -> sum(for world : Fin n. real(state[world] && not proposition[world])) == 0.0

#! The worlds where a proposition does not hold.
export define complement[n : Nat](proposition : WorldSet[n]) : WorldSet[n] !{} =
    return for world : Fin n. not proposition[world]

#! The issue resolved by supporting either truth value of a proposition.
export define settles[n : Nat](proposition : WorldSet[n]) : Issue[WorldSet[n]] !{} =
    let positive <- support[n](proposition)
    let negative_set <- complement[n](proposition)
    let negative <- support[n](negative_set)
    either[WorldSet[n]](positive, negative)
```

The meaning of a connective on states can also be chosen when building the
issue. The same `either` connective can combine tests on a discourse
state whose description has several fields.

```qvr
define has_topic(state : String * Bool) : Bool !{} =
    let (topic, _) = state
    return topic != ""

define has_answer(state : String * Bool) : Bool !{} =
    let (_, answer) = state
    return answer

define resolved(topic : String, answer : Bool) : Bool !{} =
    let issue <- either[String * Bool](has_topic, has_answer)
    issue((topic, answer))
```

```qvr example
expect resolved("", false) == false
expect resolved("weather", false) == true
expect resolved("", true) == true
```
