---
title: "Information states"
description: "Issues as predicates on information states, with conjunction, disjunction, and the support and settling of propositions over finite worlds."
---

A question can be characterized by the information that resolves it: *did Jo
leave?* is resolved by any information that establishes that Jo left or
establishes that Jo did not. This module represents an *issue*, in this sense,
as a predicate of states, and gives the operations that combine issues and
that derive them from propositions. The state can be a set of possible
worlds, as in [inquisitive semantics](https://doi.org/10.1111/lnc3.12037)
([Ciardelli, Groenendijk, & Roelofsen, 2013](https://doi.org/10.1111/lnc3.12037)),
a discourse record, or another representation of information.

## Combining issues

Let $\Sigma$ be the type of states. An issue is a predicate
$I : \Sigma \to \{0, 1\}$, and we say that $s$ *resolves* $I$ when $I(s) = 1$.
Conjunction and disjunction evaluate both issues at the same state:

$$(I \wedge J)(s) = I(s) \wedge J(s)
\qquad\qquad
(I \vee J)(s) = I(s) \vee J(s).$$

## Support

When $\Sigma$ is the powerset of a finite set $W$ of worlds, a state
$s \subseteq W$ is the set of worlds that the information leaves open. It
supports a proposition $p \subseteq W$ when every open world is in $p$, and it
settles $p$ when it supports $p$ or supports its complement:

$$s \models p \iff s \subseteq p
\qquad\qquad
s \models {?p} \iff s \subseteq p \ \text{ or }\ s \subseteq W \setminus p.$$

Both predicates are *downward closed*: if $s$ resolves the issue and
$t \subseteq s$, then $t$ resolves it, so that adding information never undoes
a resolution. The empty state, in which no world is open, supports every
proposition. Conjunction and disjunction preserve downward closure.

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

The example settles the proposition $\{w_0, w_2\}$ in a three-world model. The
state $\{w_0, w_2\}$ supports it, the state $\{w_1\}$ supports its complement,
and the state $\{w_0, w_1\}$ leaves it open.

```qvr
define settles_first_and_last(state : WorldSet[3]) : Bool !{} =
    let issue <- settles[3]([true, false, true])
    issue(state)
```

```qvr example
expect settles_first_and_last([true, false, true])
expect settles_first_and_last([false, true, false])
expect not settles_first_and_last([true, true, false])
expect settles_first_and_last([false, false, false])
```

## Issues over other states

The connectives do not depend on the choice of $\Sigma$. Here `either`
combines two tests on a discourse state with a topic and an answer:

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

The module [`information_states.alternatives`](information_states/alternatives.qvr.md)
derives issues from a family of propositions, one for each candidate answer.

## References

- Ciardelli, I., Groenendijk, J., & Roelofsen, F. (2013). Inquisitive semantics: A new notion of meaning. *Language and Linguistics Compass*, 7(9), 459–476. [doi:10.1111/lnc3.12037](https://doi.org/10.1111/lnc3.12037)
