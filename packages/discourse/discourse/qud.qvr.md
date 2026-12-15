# A typed stack of questions under discussion

A discourse is organized by the questions its participants are trying to
answer. On the view of [Roberts (2012)](https://doi.org/10.3765/sp.5.6),
these *questions under discussion* (QUDs) form a stack: asking a question
pushes it, and resolving it pops it, returning attention to the question
below. The stack decides which question a response answers, and so which
reading of a later utterance is relevant.

Questions differ in kind. A polar question denotes a set of worlds, a degree
question a family of thresholds, and a question asked about a continuous
quantity a function from worlds to answers. A stack that held only one kind
would force every question into a common encoding. This module instead
gives the stack a type that records the type of every question on it, so
that `pop` returns the top question at its own type, and the type of the
remaining stack is known statically. The construction is a heterogeneous
list, with one type argument per frame.

```qvr
#! The empty stack.
export family Empty : Type
    constructor NoQuestion : Empty

#! A stack whose top question has type `Top` over a remainder of type
#! `Rest`.
export family Frame[Top : Type, Rest : Type] : Type
    constructor Asked : Top * Rest -> Frame[Top, Rest]

#! Push `question` onto `rest`.
export define push[Top : Type, Rest : Type](question : Top, rest : Rest) : Frame[Top, Rest] !{} =
    return Asked(question, rest)

#! The top question and the remainder of a non-empty stack.
export define pop[Top : Type, Rest : Type](stack : Frame[Top, Rest]) : Top * Rest !{} =
    case stack
        Asked(question, rest) =>
            return (question, rest)
```

A stack of type `Frame[Bool[Fin 3], Frame[Real, Empty]]` holds a polar
question over three worlds on top of a question whose answer is a real
number. Popping it returns the polar question at type `Bool[Fin 3]` and a
stack of type `Frame[Real, Empty]`; popping that returns the real-valued
question and the empty stack. Popping the empty stack is a type error, not
a runtime failure.

```qvr
define two_questions() : Frame[Bool[Fin 3], Frame[Real, Empty]] !{} =
    let lower <- push(2.5, NoQuestion)
    push([true, false, true], lower)

define unwound() : Bool[Fin 3] * Real !{} =
    let stack <- two_questions()
    let top <- pop(stack)
    let below <- pop(top[1])
    return (top[0], below[0])
```

```qvr example
expect unwound() == ([true, false, true], 2.5) exactly
```

## References

- Roberts, C. (2012). Information structure in discourse: Towards an integrated formal theory of pragmatics. *Semantics and Pragmatics*, 5, 6:1–69. [doi:10.3765/sp.5.6](https://doi.org/10.3765/sp.5.6)
